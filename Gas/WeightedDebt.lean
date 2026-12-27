module

public import Gas.Reweight
public import Gas.Expense

/-!
# An error bound independent of the finite change of short counts
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {K j B : ℕ} {q : Counts K → ℝ} {S : Finset (Counts K)} {F G : Shape → ℝ} {A δ x : ℝ}

theorem reweight_cons (hj : K < j) (M : Shape) :
    reweight q S (j ::ₘ M) = reweight q S M := by
  have h : counts K (j ::ₘ M) = counts K M := by
    funext i
    have he := (length_le i).trans_lt hj
    simp [counts,he.ne]
  simp only [reweight,h]

theorem weighted_debt (hq : ∀ m, 0 ≤ q m) (hn : 0 < N) (hb : B+B ≤ N)
    (h : ∀ n ≥ B, E n (reweight q S) ≤ 2) :
    E N (fun M => debt K M * reweight q S M) ≤ perCycle K * 2 + 8/N := by
  let P := reweight q S
  let W (j : ℕ) := E N (fun M => marked j M * P M)
  have hw (j) : 0 ≤ W j := E_nonneg (fun M => mul_nonneg (marked_nn _ _) (reweight_nn hq _ _)) _
  have hw' : ∑ j ∈ Icc (K+1) N, W j ≤ (N:ℝ)*2 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega : 1 ≤ K+1) le_rfl)
      (fun j _ _ => hw j)).trans ?_
    rw [show (∑ j ∈ Icc 1 N, W j) = N * E N P from total_marked N P]
    exact mul_le_mul_of_nonneg_left (h N (by omega)) (Nat.cast_nonneg _)
  have hw'' (j : ℕ) (hj : j ∈ Icc (K+1) N) :
      dropAt j * W j ≤ dropAt j * 2 + 4/(N:ℝ)^2 * W j := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    have hp := drop_pos (show 0 < j by omega)
    rcases le_or_gt (j+j) N with hs|hs
    · have hh : W j ≤ 2 := by
        unfold W P
        rw [marked_insert (by omega : 0 < j) hr]
        simp_rw [reweight_cons (show K < j from hl)]
        exact h _ (by omega)
      exact (mul_le_mul_of_nonneg_left hh hp.le).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw _)))
    exact (mul_le_mul_of_nonneg_right (drop_large (by omega) hn hs) (hw _)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [E_debt]
  refine (sum_le_sum hw'').trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (drop_sum K N) (by positivity))
    ((mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 4/(N:ℝ)^2)).trans_eq (by field_simp;ring))

theorem weighted_lift (s : Smooth N F G A δ) (hq : ∀ m, 0 ≤ q m)
    (hn : 0 < N) (hb : B+B ≤ N) (h : ∀ n ≥ B, E n (reweight q S) ≤ 2)
    (he : ShortBound N K F (reweight q S) x) :
    E N (fun M => |F M - reweight q S M|) ≤
      x + 2*(expense N K A δ + 16*A*(perCycle K * 2 + 8/N)) := by
  have ht := fits_short (N := N) (K := K) s.pos.le (reweight_nn hq S)
  simp only [reweight_short] at ht
  refine (sign_lift (s.fits K) ht he).trans ?_
  rw [E_scale]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (s.debit_sum hn K)
    (mul_le_mul_of_nonneg_left (weighted_debt hq hn hb h)
      (mul_nonneg (by norm_num) s.pos.le))) zero_le_two) _

end Dilute
