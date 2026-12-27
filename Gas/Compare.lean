module

public import Gas.EnsembleTrace

/-!
# Relative thermal bounds with a projection

Only the reference dynamics must commute with the projection.
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} {g β D : ℝ} (e : Slots N k)

theorem projected_change {R : Raw L N} (hr : Rᵀ = R) (g β μ : ℝ) :
    (1+β*μ)*tagZ L e g β + β*(tagT L e g β * (pathGen L N g - R)).trace ≤
      Real.exp (β*μ) * (thermal R β * bath L e).trace := by
  have h := thermal_change (pathGen_symm L N g) hr (bath L e) β μ
  rw [bath_tr,bath_mul,mul_sub,← Matrix.mul_assoc (bath L e) R,← Matrix.mul_assoc
    (bath L e) (bath L e),bath_mul,mul_sub,trace_sub] at h
  change (1+β*μ)*tagZ L e g β ≤ β * ((paths L N g β * (bath L e * R * bath L e)).trace -
    (paths L N g β * (bath L e * pathGen L N g)).trace) + _ at h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (paths _ _ _ _) (bath _ _),trace_mul_cycle,
    ← tagT,tagT_bath,← Matrix.mul_assoc,← tagT] at h
  rw [mul_sub,trace_sub]
  linarith only [h]

def splitH (L : ℕ) (e : Slots N k) (g : ℝ) := (1/2:ℝ) • tagK L e + core L e g

theorem splitH_tr (L : ℕ) (g : ℝ) : (splitH L e g)ᵀ = splitH L e g := by
  rw [splitH,transpose_add,transpose_smul,tagK,core,box_transpose,box_transpose,
    transpose_one,transpose_one,pathGen_symm,pathGen_symm]

theorem splitH_trace (g : ℝ) (hb : 0 < β) :
    (thermal (splitH L e g) β * bath L e).trace =
      (liftAll k (walk L (β/2))).trace * sectorZ L (N-k) g β := by
  have hp : ((1/2:ℝ) • pathGen L k 0)ᵀ = (1/2:ℝ) • pathGen L k 0 := by
    rw [transpose_smul,pathGen_symm]
  rw [splitH,tagK,core,← box_smul,box_thermal e hp (pathGen_symm _ _ _),thermal_scale,
    show β*(1/2) = β/2 by ring,← paths,← paths,paths_free (half_pos hb),bath,
    box_mul,Matrix.mul_one,box_trace,sym_paths]

theorem excess_tag (hg : 0 ≤ g) (hb : 0 ≤ β) (L : ℕ) :
    (tagT L e g β * tagK L e).trace / 2 ≤
      (tagT L e g β * (pathGen L N g - splitH L e g)).trace := by
  have hh : 0 ≤ (tagT L e g β * diagonal (touch e g)).trace :=
    sum_nonneg fun X _ => by
      rw [diag_apply,mul_diagonal]
      exact mul_nonneg (tagged_nn _ hg hb _ _) (touch_nn _ hg _)
  rw [gen_split e,splitH,mul_sub,mul_add,mul_add,mul_add,Matrix.mul_smul,
    trace_sub,trace_add,trace_add,trace_add,trace_smul,smul_eq_mul]
  linarith only [hh]


theorem Regime.named_kinetic (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) :
    side L^2 * (tagT L e g β * tagK L e).trace ≤
      2*D*tagCost D k * sectorZ L N g β := by
  have hy := projected_change e (splitH_tr e L g) g β 0
  rw [mul_zero,Real.exp_zero,one_mul,splitH_trace e g a.warm] at hy
  have := a.pos
  have hh : (liftAll k (walk L (β/2))).trace * sectorZ L (N-k) g β ≤
      tagCost D k * sectorZ L N g β :=
    (mul_le_mul (heat_trace k a.d1 a.half_time) (a.remove_warm hl hb k)
      (sector_pos _ _ _ _).le (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have he : β*(tagT L e g β * tagK L e).trace ≤ 2*(tagCost D k * sectorZ L N g β) := by
    linarith only [hh,hy,tag_pos e L g β,
      mul_le_mul_of_nonneg_left (excess_tag e a.repulsive a.warm.le L) a.warm.le]
  have ht := (zero_le_one.trans (tagCost_one a.d1 k))
  have hz := sector_pos L N g β
  apply le_of_mul_le_mul_left _ a.warm
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (side L)),
    mul_le_mul_of_nonneg_right a.time (show 0 ≤ tagCost D k * sectorZ L N g β by positivity)]

end Dilute
