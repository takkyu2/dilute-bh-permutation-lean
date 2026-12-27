module

public import Gas.Rank

/-!
# The ℓ¹ space of cycle fractions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev Masses := ↥(lp (fun _ : ℕ => ℝ) 1)

/-- Only used on summable inputs. -/
def pack (v : ℕ → ℝ) : Masses :=
  if h : Memℓp v 1 then ⟨v,h⟩ else 0

def sortMass (M : Pieces) := pack (ranked M)

def lengths (a : ℝ) (M : Shape) : Pieces := M.map (fun j : ℕ => (j:ℝ) * a)

def fractions (N : ℕ) (M : Shape) := sortMass (lengths (N:ℝ)⁻¹ M)

variable {M U : Pieces} {x y : ℝ}

theorem sortMass_apply (M : Pieces) (i : ℕ) : sortMass M i = ranked M i := by
  have h : Memℓp (ranked M) 1 := by
    rw [memℓp_gen_iff (by simp)]
    simpa using (ranked_sum M).summable.norm
  rw [sortMass,pack,dite_eq_left h]

theorem norm_masses (v : Masses) : ‖v‖ = ∑' i, |v i| := by
  simpa using lp.norm_eq_tsum_rpow (by simp) v

theorem Valid.norm (h : Valid M) : ‖sortMass M‖ = M.sum := by
  rw [norm_masses]
  simpa only [sortMass_apply,abs_of_nonneg (h.ranked_nn _)] using
    (show (∑' i, |ranked M i|) = M.sum from by
      simp_rw [abs_of_nonneg (h.ranked_nn _)]
      exact (ranked_sum M).tsum_eq)

theorem dist_ranked_of_le (h : ∀ i, ranked M i ≤ ranked U i) :
    dist (sortMass U) (sortMass M) = U.sum - M.sum := by
  rw [dist_eq_norm,norm_masses,lp.coeFn_sub]
  simp_rw [Pi.sub_apply,sortMass_apply,abs_of_nonneg (sub_nonneg.mpr (h _))]
  exact ((ranked_sum U).sub (ranked_sum M)).tsum_eq

theorem Valid.dist_of_le (hu : Valid U) (h : M ≤ U) :
    dist (sortMass U) (sortMass M) = U.sum - M.sum :=
  dist_ranked_of_le (ranked_mono hu h)

theorem Valid.dist_cons (hm : Valid M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (sortMass (x ::ₘ M)) (sortMass (y ::ₘ M)) = |x-y| := by
  rcases le_total x y with h|h
  · rw [dist_comm,dist_ranked_of_le (hm.replace hy h),abs_of_nonpos (sub_nonpos.mpr h)]
    simp
  rw [dist_ranked_of_le (hm.replace hx h),abs_of_nonneg (sub_nonneg.mpr h)]
  simp

theorem Valid.add {U : Pieces} (hm : Valid M) (hu : Valid U) : Valid (M+U) := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (hm a) (hu a)

theorem valid_lengths (hx : 0 ≤ x) (M : Shape) : Valid (lengths x M) := by
  intro z hz
  unfold lengths at hz
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hz
  exact mul_nonneg (Nat.cast_nonneg _) hx

theorem sum_lengths (x : ℝ) (M : Shape) : (lengths x M).sum = M.sum * x := by
  induction M using Multiset.induction_on with
  | empty => simp [lengths]
  | cons a M ih => simp [lengths] at ih ⊢;rw [ih,add_mul]

theorem lengths_scale_le (M : Shape) (hx : 0 ≤ x) (h : x ≤ y) (i : ℕ) :
    ranked (lengths x M) i ≤ ranked (lengths y M) i := by
  refine ranked_order (valid_lengths (hx.trans h) M) ?_ i
  intro t _
  induction M using Multiset.induction_on with
  | empty => simp [lengths]
  | cons j M ih =>
    unfold lengths at ih ⊢
    rw [Multiset.map_cons,Multiset.map_cons]
    by_cases ht : t < j*x
    · have hj := ht.trans_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j))
      rw [Multiset.filter_cons_of_pos _ ht,Multiset.filter_cons_of_pos _ hj,
        Multiset.card_cons,Multiset.card_cons]
      exact Nat.succ_le_succ ih
    rw [Multiset.filter_cons_of_neg _ ht]
    exact ih.trans (Multiset.card_le_card
      (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _)))

theorem larger_cons (hxy : x ≤ y) {t : ℝ}
    (h : (M.filter (t < ·)).card ≤ (U.filter (t < ·)).card) :
    ((x ::ₘ M).filter (t < ·)).card ≤ ((y ::ₘ U).filter (t < ·)).card := by
  by_cases ht : t < x
  · rw [Multiset.filter_cons_of_pos _ ht, Multiset.filter_cons_of_pos _ (ht.trans_le hxy),
      Multiset.card_cons, Multiset.card_cons]
    exact Nat.succ_le_succ h
  rw [Multiset.filter_cons_of_neg _ ht]
  exact h.trans (Multiset.card_le_card
    (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _)))

end Dilute
