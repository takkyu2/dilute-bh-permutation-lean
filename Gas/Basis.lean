module

public import Gas.Projection

/-!
# Occupation count in a basis containing the flat orbital
-/
@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def frame0 (L : ℕ) := cosineMatrix L (L+3)

theorem frame0_iso (L : ℕ) : (frame0 L)ᵀ * frame0 L = 1 :=
  cosine_orthogonal le_rfl

theorem frame0_flat (x : Site L) :
    frame0 L x 0 = (Real.sqrt (volume L))⁻¹ := by
  have h (y : Site L) : stationary (L+3) 0 y = 1 := by
    simp [stationary,cube_top,wave3,BH.wave,BH.theta]
  simp only [frame0,cosineMatrix,of_apply,cosine,cube_top,mem_univ,ite_true,
    Pi.smul_apply,smul_eq_mul,dotProduct,h,mul_one,sum_const,card_univ,nsmul_eq_mul]
  rfl

def dz (x : Site L) : ℝ := if x = 0 then 1 else 0

theorem frame0_diag (L : ℕ) : (frame0 L)ᵀ * flat L * frame0 L = diagonal dz := by
  have h : flat L = frame0 L * diagonal dz * (frame0 L)ᵀ := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [mul_diagonal,transpose_apply,dz,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true,frame0_flat,flat,of_apply,← sq,inv_pow,
      Real.sq_sqrt (volume_pos L).le]
  rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,frame0_iso,Matrix.one_mul,
    Matrix.mul_assoc,frame0_iso,Matrix.mul_one]

def coeff (v : Config L N → ℝ) := (liftAll N (frame0 L))ᵀ *ᵥ v

theorem coeff_defects (v : Config L N → ℝ) :
    defects v = ∑ X, countOut X * coeff v X ^ 2 := by
  simp only [countOut,sum_mul]
  rw [sum_comm (s := (univ : Finset (Config L N)))]
  apply sum_congr rfl
  intro i _
  let R := liftAll N (frame0 L)
  have hr : Rᵀ * R = 1 := lift_ortho N (frame0_iso L)
  have hv : R *ᵥ coeff v = v := by
    change R *ᵥ Rᵀ *ᵥ v = _
    rw [mulVec_mulVec,mul_eq_one_comm.mp hr,one_mulVec]
  have he : Rᵀ * excited L i * R = 1 - slot i (diagonal dz) := by
    rw [excited,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hr,
      lift_slot i _ _ (frame0_iso L),frame0_diag]
  conv_lhs => rw [← hv]
  rw [← vecMul_transpose,← dotProduct_mulVec]
  simp only [← mulVec_transpose,transpose_transpose,mulVec_mulVec,← Matrix.mul_assoc,he,
    sub_mulVec,one_mulVec,dotProduct,Pi.sub_apply,slot_diag]
  apply sum_congr rfl
  intro X _
  unfold outside dz
  split <;> ring

end Dilute
