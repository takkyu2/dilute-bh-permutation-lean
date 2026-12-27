module

public import Gas.Expand
public import Gas.Trial
public import Gas.Coupling

/-!
# Matching leading terms for the trial and lower bounds
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r b : ℝ}

def reference (L N : ℕ) (g r : ℝ) := coupling L g r / 2 * (N^2 / volume L)

theorem reference_nn (L N : ℕ) (hg : 0 ≤ g) (r : ℝ) : 0 ≤ reference L N g r :=
  mul_nonneg (div_nonneg (coupling_pos _ hg _) zero_le_two)
    (div_nonneg (sq_nonneg _) (volume_pos _).le)

theorem walk_square (s : ℝ) (X : Config L N) : N^2 / volume L ≤ cross s X X := by
  let f (z) := ∑ i, walk L (s/2) (X i) z
  have hh : ∑ z, f z = N := by
    unfold f; rw [sum_comm];simp only [walk_row,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_fin,mul_one]
  have hv := volume_pos L
  have hm : ∑ z, ((volume L * f z - N)^2) ≥ 0 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow,← mul_assoc, sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← sum_mul,hh,sum_const,card_univ,nsmul_eq_mul] at hm
  rw [factor_cross,div_le_iff₀ hv]
  change (N:ℝ)^2 ≤ (∑ z, f z * f z) * volume L
  simp only [← sq]
  apply le_of_mul_le_mul_left _ hv
  change 0 ≤ _ + volume L * _ at hm
  linarith only [hm]

theorem leading_low (hg : 0 ≤ g) (hr : r^2 ≤ side L^2)
    (h : ∀ x, walk L (r^2) x x ≤ b) (X : Config L N) :
    reference L N g r - coupling L g r / 2 * (N*b) ≤ leading g r X := by
  rw [reference,← mul_sub,leading]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (coupling_pos _ hg _) zero_le_two)
  apply sub_le_iff_le_add.mpr
  refine (walk_square (r^2) X).trans ?_
  have he (i : Fin N) : ∑ j, walk L (r^2) (X i) (X j) ≤
      (∑ j ∈ others i, pairTest g r (X i) (X j)) + b := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add (sum_le_sum fun j _ =>
      le_div_self (walk_nonneg (sq_nonneg _) _ _) (corr_pos hg hr _ _) (corr_top hg _ _ _))
      (h _)
  simpa only [cross,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin] using (sum_le_sum (s := univ) fun i _ => he i)

theorem leading_high (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (hu : loss L N g r ≤ 1/2) :
    (trialLaw L N hg hr).avg (leading g r) ≤ reference L N g r * (1+2*loss L N g r) := by
  unfold leading
  simp only [Law.smul,Law.sum]
  have h (i : Fin N) := sum_le_sum (s := others i) fun j hj =>
    trial_pair hg hr hu i j (others_ne hj).symm
  unfold reference
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (coupling_pos _ hg _) zero_le_two)
  have hv := volume_pos L
  have hp := loss_nn L N hg r
  refine (sum_le_sum (s := univ) fun i _ => (h i).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  ring

end Dilute
