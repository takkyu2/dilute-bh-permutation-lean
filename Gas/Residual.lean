module

public import Gas.Slopes

/-!
# The shifted commutator vanishes on the flat tag subspace
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Gentle (β C : ℝ) (f : Config L k → ℝ) : Prop where
  size : ∀ U, (f U)^2 ≤ C
  grad : ∀ U, β * ∑ a, slope f U a ^ 2 ≤ C

structure Slow (β C μ : ℝ) (f : Config L k → ℝ) : Prop extends Gentle β C f where
  low : β * μ ≤ C
  nn : 0 ≤ μ
  eigen : pathGen L k 0 *ᵥ f = μ • f

variable {C β μ : ℝ} {f h : Config L k → ℝ}

theorem gentle_one (L k : ℕ) (hc : 1 ≤ C) : Gentle β C (fun _ : Config L k => 1) := by
  constructor
  · simpa using hc
  intro U
  simpa [slope] using zero_le_one.trans hc

theorem Slow.diff (hf : Slow β C μ f) (U : Config L k) :
    (∑ a, slope f U a) = μ * f U := by
  rw [← free_action,hf.eigen,Pi.smul_apply,smul_eq_mul]

variable (e : Slots N k)

theorem residual_action (g : ℝ) (hf : Slow β C μ f) (v : Config L N → ℝ) (X : Config L N) :
    (residual g β μ (mark e f) *ᵥ v) X =
    -(β * ∑ a, slope f (tags e X) a * slopeT e v X a) := by
  simp only [residual,smul_mulVec,sub_mulVec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    mark_apply,ad_action,slopeT,mul_sub,sum_sub_distrib,← sum_mul,hf.diff]
  ring

theorem residual_zero (g : ℝ) (hf : Slow β C μ f) :
    residual g β μ (mark e f) * tagFlat L e = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext X
  rw [← mulVec_mulVec,residual_action e g hf]
  simp only [slopeT,tagFlat_action,rest_jump,sub_self,mul_zero,sum_const_zero,neg_zero,
    zero_mulVec,Pi.zero_apply]

theorem residual_adj (g : ℝ) (hf : Slow β C μ f) (v : Config L N → ℝ) (X : Config L N) :
    ((residual g β μ (mark e f))ᵀ *ᵥ v) X =
      β * (∑ a, slope f (tags e X) a * slopeT e v X a) -
        2 * (β*μ) * f (tags e X) * v X := by
  have he : (residual g β μ (mark e f))ᵀ =
      -residual g β μ (mark e f) - (2*(β*μ)) • mark e f := by
    simp only [residual,transpose_smul,transpose_sub,mark_tr,
      ad_transpose _ (pathGen_symm _ _ _)]
    module
  rw [he,sub_mulVec,neg_mulVec,smul_mulVec,Pi.sub_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul,mark_apply,residual_action e g hf]
  ring

end Dilute
