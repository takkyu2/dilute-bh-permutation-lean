module

public import Gas.TagPositions

/-!
# All position moments for a fixed number of named particles
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} (e : Slots N k) {C D g β : ℝ}

def joinedLaw (e : Slots N k) (q : Law (Config L (N-k))) : Law (Config L N) where
  pm X := (volume L^k)⁻¹ * q.pm (rest e X)
  nn _ := mul_nonneg (by have := volume_pos L;positivity) (q.nn _)
  mass := by
    rw [sum_split e (fun _ : Config L k => (volume L^k)⁻¹) q.pm,
      q.mass,mul_one,sum_const,card_univ,nsmul_eq_mul,card_config,
      mul_inv_cancel₀ (pow_ne_zero _ (volume_pos L).ne')]

theorem joined_avg (q : Law (Config L (N-k))) (f : Config L k → ℝ)
    (h : Config L (N-k) → ℝ) :
    (joinedLaw e q).avg (fun X => f (tags e X) * h (rest e X)) =
      ((∑ U, f U) / volume L^k) * q.avg h := by
  simp only [Law.avg,joinedLaw]
  rw [div_eq_mul_inv,sum_mul,← sum_split e (fun U => f U * (volume L^k)⁻¹)
    (fun V => h V * q.pm V)]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem subset_split (I : Finset (Fin N)) (w : Fin N → ℝ) :
    ∏ i ∈ I, w i = (∏ i ∈ univ.filter (fun i => e (.inl i) ∈ I), w (e (.inl i))) *
      ∏ i ∈ univ.filter (fun i => e (.inr i) ∈ I), w (e (.inr i)) := by
  simpa only [← prod_filter,show univ.filter (fun i => i ∈ I) = I by ext; simp] using prod_slots e (fun i => if i ∈ I then w i else 1)

theorem uniform_avg (I : Finset (Fin k)) (f : Fin k → Site L → ℝ) :
    (∑ U : Config L k, ∏ i ∈ I, f i (U i)) / volume L^k =
      ∏ i ∈ I, (1 / volume L * ∑ x, f i x) := by
  let u (i : Fin k) (x : Site L) := if i ∈ I then f i x else 1
  have hp (U : Config L k) : (∏ i, u i (U i)) = ∏ i ∈ I, f i (U i) := by
    simp [u]
  simp_rw [← hp]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Site L) u,
    ← show ∏ _ : Fin k, volume L = volume L^k by simp,← prod_div_distrib]
  have h (i : Fin k) : (∑ x, u i x) / volume L =
      if i ∈ I then 1/volume L * ∑ x, f i x else 1 := by
    by_cases hi : i ∈ I
    · simp [u,hi,div_eq_inv_mul]
    simp only [u,ite_eq_right hi,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (volume_pos L).ne'
  simp only [h,← prod_filter,show univ.filter (fun i => i ∈ I) = I by ext; simp]


theorem Local.joined {q : Law (Config L (N-k))} (c : Local q C) :
    Local (joinedLaw e q) C := by
  refine ⟨c.one,?_⟩
  intro I f hf
  let a := fun i => e (.inl i)
  let b := fun i => e (.inr i)
  let F := fun i => f (a i)
  let G := fun i => f (b i)
  let J := univ.filter fun i => a i ∈ I
  let K := univ.filter fun i => b i ∈ I
  have he (X : Config L N) :
      ∏ i ∈ I, f i (X i) = (∏ i ∈ J, F i (tags e X i)) * ∏ i ∈ K, G i (rest e X i) :=
    subset_split e I (fun i => f i (X i))
  simp only [he]
  rw [joined_avg e q (fun U => ∏ i ∈ J, F i (U i)) (fun V => ∏ i ∈ K, G i (V i)),
    uniform_avg J F, subset_split e I (fun i => C/volume L * ∑ x, f i x),mul_left_comm]
  have hv := volume_pos L
  refine mul_le_mul (prod_le_prod₀ (fun i _ => mul_nonneg (by positivity)
    (sum_nonneg fun x _ => hf _ _)) (fun i _ =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c.one hv.le)
        (sum_nonneg fun x _ => hf _ _))) (c.bound K G (fun _ _ => hf _ _)) ?_ ?_
  · exact q.nonneg fun _ => prod_nonneg fun _ _ => hf _ _
  exact prod_nonneg fun _ _ => mul_nonneg (div_nonneg (zero_le_one.trans c.one) hv.le)
    (sum_nonneg fun _ _ => hf _ _)

theorem Local.dominate {p q : Law (Config L N)} (c : Local q C)
    {U : ℝ} (hu : 1 ≤ U) (h : ∀ X, p.pm X ≤ U*q.pm X) :
    Local p (U*C) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hu c.one,?_⟩
  intro I f hf
  by_cases hi : I = ∅
  · simp [hi,Law.const]
  have hv := volume_pos L
  have hc := zero_le_one.trans c.one
  have hh : (p.avg fun X => ∏ i ∈ I, f i (X i)) ≤ U * q.avg (fun X => ∏ i ∈ I, f i (X i)) := by
    rw [Law.avg,Law.avg,mul_sum]
    exact sum_le_sum fun X _ => (mul_le_mul_of_nonneg_left (h X)
      (prod_nonneg fun i _ => hf i (X i))).trans_eq (mul_left_comm _ _ _)
  refine hh.trans ((mul_le_mul_of_nonneg_left (c.bound I f hf) (zero_le_one.trans hu)).trans ?_)
  simp only [mul_div_assoc,mul_assoc,prod_mul_distrib,prod_const]
  rw [mul_left_comm U]
  gcongr
  · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _)
  exact le_self_pow₀ hu (card_pos.mpr (nonempty_iff_ne_empty.mpr hi)).ne'


def localCost (D : ℝ) (k : ℕ) := 2*tagCost D k*inflation D

theorem Regime.named_local (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) :
    Local (tagLaw (L := L) e a.repulsive a.warm.le) (localCost D k) := by
  have h := ((a.fewer (Nat.sub_le N k)).localLaw hl).joined e
  have ht := tagCost_one a.d1 k
  apply h.dominate (by linarith : 1 ≤ 2*tagCost D k)
  intro X
  exact (a.tag_point e hl hb X).trans (mul_le_mul_of_nonneg_right (by linarith)
    ((joinedLaw e (Dilute.positions L (N-k) g β)).nn _))

theorem Regime.localCost_two (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) (k : ℕ) :
    2 ≤ localCost D k := by
  unfold localCost
  exact le_mul_of_one_le_right (by linarith [tagCost_one a.d1 k] : 0 ≤ 2*tagCost D k)
    (a.localLaw hl).one |>.trans' (by linarith [tagCost_one a.d1 k])

end Dilute
