module

public import Gas.SymTrace

/-!
# Two thermal tangents for an approximate eigenoperator
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def residual (g β μ : ℝ) (C : Raw L N) := β • (ad (pathGen L N g) C - μ • C)

theorem residual_tr (g β μ : ℝ) (C : Raw L N) :
    residual g β (-μ) Cᵀ = -(residual g β μ C)ᵀ := by
  rw [residual,residual,transpose_smul,transpose_sub,ad_transpose C (pathGen_symm _ _ _),
    transpose_smul,neg_smul,sub_neg_eq_add,← smul_neg,neg_sub,sub_neg_eq_add,add_comm]

theorem residual_sym (g β μ : ℝ) (M : Raw L N) :
    residual g β μ (M * sym L N) = residual g β μ M * sym L N := by
  simp only [residual,ad,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,← sym_gen]

variable (e : Slots N k) (g β : ℝ)

theorem ipT_support {C : Raw L N} (hc : bath L e * Cᵀ = Cᵀ) (D : Raw L N) :
    ipT e g β C D = (paths L N g β * (Cᵀ * D)).trace / sectorZ L N g β := by
  rw [ipT,aveT,tagT,Matrix.mul_assoc,← Matrix.mul_assoc (bath L e),hc]

theorem thermal_tangent {C : Raw L N} (hc : bath L e * Cᵀ = Cᵀ) (hc' : bath L e * C = C)
    (μ : ℝ) :
    ipT e g β C C ≤ ipT e g β C (residual g β μ C) +
      Real.exp (β*μ) * ipT e g β Cᵀ Cᵀ := by
  have ht : bath L e * (Cᵀ)ᵀ = (Cᵀ)ᵀ := by rw [transpose_transpose,hc']
  rw [residual,ipT_scale,ipT_sub,ipT_scale,ipT_support e g β hc,ipT_support e g β hc,
    ipT_support e g β ht,transpose_transpose,ad]
  simp only [← mul_div_assoc,← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ (sector_pos _ _ _ _).le
  have h := thermal_change (pathGen_symm L N g) (pathGen_symm L N g) C β μ
  unfold paths
  linarith only [h]

theorem tangent_rev {C : Raw L N} (hc : bath L e * Cᵀ = Cᵀ) (hc' : bath L e * C = C)
    (μ : ℝ) :
    ipT e g β Cᵀ Cᵀ ≤ -(ipT e g β (residual g β μ C)ᵀ Cᵀ) +
      weight μ β * ipT e g β C C := by
  have ht : bath L e * (Cᵀ)ᵀ = (Cᵀ)ᵀ := by rw [transpose_transpose,hc']
  have h := thermal_tangent e g β ht hc (-μ)
  rw [residual_tr,transpose_transpose,mul_neg,← neg_mul,← weight,
    ipT_sym e g β Cᵀ (-(residual _ _ _ _)ᵀ)] at h
  simpa only [ipT,aveT,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,
    trace_neg,neg_div] using h

theorem forward {C : Raw L N} (hc : bath L e * Cᵀ = Cᵀ) (hc' : bath L e * C = C)
    (μ : ℝ) :
    weight μ β * ipT e g β C C ≤ weight μ β * ipT e g β C (residual g β μ C) +
      ipT e g β Cᵀ Cᵀ := by
  have h := mul_le_mul_of_nonneg_left (thermal_tangent e g β hc hc' μ) (weight_pos μ β).le
  rw [mul_add,← mul_assoc (weight μ β) (Real.exp _),weight,← Real.exp_add,neg_mul,
    neg_add_cancel,Real.exp_zero,one_mul] at h
  simpa only [weight,neg_mul] using h

end Dilute
