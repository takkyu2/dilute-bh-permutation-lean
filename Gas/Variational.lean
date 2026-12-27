module

public import Gas.Leading
public import Gas.Errors

/-!
# A finite-temperature variational bound from the pair product
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β r : ℝ}

theorem pot_le_form {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : SqR ι} (hr : Rᵀ = R) (hb : 0 < β) (v : ι → ℝ) :
    pot R β * (v ⬝ᵥ v) ≤ v ⬝ᵥ R *ᵥ v := by
  obtain ⟨U,E,hu,he⟩ := split_real hr
  have hh (i : ι) : pot R β ≤ E i := by
    have hl := Real.log_le_log (weight_pos (E i) β) (single_le_sum
      (s := univ) (f := fun j => weight (E j) β)
      (fun j _ => (weight_pos _ _).le) (mem_univ i))
    rw [weight,Real.log_exp] at hl
    rw [pot,total_form hu he,div_le_iff₀ hb]
    linarith
  have hu' := mul_eq_one_comm.mp hu
  have hv : v ⬝ᵥ v = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,hu',one_mulVec]
  rw [hv]
  conv_rhs => rw [he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  rw [dotProduct,dotProduct,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mulVec_diagonal, mul_left_comm ((Uᵀ *ᵥ v) i) (E i)]
    exact mul_le_mul_of_nonneg_right (hh i) (mul_self_nonneg _)

theorem trial_form (N : ℕ) (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (hb : 0 < β) :
    pot (extH N g (0 : Landscape L)) β ≤ (trialLaw L N hg hr).avg (payment g r) := by
  obtain ⟨v,hv⟩ := (B_image_iff (jastrow g r : Config L N → ℝ)).mpr (jas_symm _ _)
  have he : pathGen L N g * B L N = B L N * extH N g 0 := external_acts N g _
  have h := pot_le_form (ext_symm N g (0 : Landscape L)) hb v
  rw [← B_pair v v,← B_pair v (extH _ _ _ *ᵥ v),mulVec_mulVec] at h
  have hrw := congrArg (fun A => A *ᵥ v) he
  erw [← hrw,← mulVec_mulVec,hv] at h
  simp only [dotProduct,action_jas hg hr,← sq,mul_left_comm (jastrow _ _ _) (payment _ _ _)] at h
  simp only [Law.avg,trialLaw, ← mul_div_assoc,← sum_div]
  rw [le_div_iff₀ (trial_pos _ hg hr)]
  exact h

theorem upper_free (N : ℕ) (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2) (hb : 0 < β)
    (hl : loss L N g r ≤ 1/2) (hs : size L N g r 2 ≤ 1/2) :
    pot (extH N g (0 : Landscape L)) β ≤
      reference L N g r * (1+2*loss L N g r) + N * (24 * size L N g r 2 ^ 2) := by
  have h := (abs_le.mp ((trial_local hg hu hl).payment_error hg hr hu hs)).2
  linarith only [h,leading_high hg hu hl,trial_form N hg hu hb]

end Dilute
