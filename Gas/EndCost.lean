module

public import Gas.ResidualBound

/-!
# Normalized kinetic and commutator estimates on the tagged sector
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) {C D g β μ : ℝ} {f h : Config L k → ℝ}

def endCost (D C : ℝ) (k : ℕ) :=
  (16*C^2*D^2+4*C^2+8*C^4)*tagCost D k

theorem Regime.unit_trace (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) : ipT e g β (1 : Raw L N) 1 ≤ tagCost D k := by
  rw [ipT_one,div_le_iff₀ (sector_pos _ _ _ _)]
  exact a.tag_upper e hl hb

theorem Regime.tag_scaled (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) :
    β * aveT e g β (tagK L e) ≤ 2*D^2*tagCost D k := by
  have h := a.named_kinetic e hl hb
  have hv : 0 ≤ (tagT L e g β * tagK L e).trace := by
    rw [← tagT_square,covar]
    apply sum_nonneg
    intro j _
    have hh := sum_nonneg (s := univ) fun X _ => sum_nonneg (s := univ) fun b _ =>
      sq_nonneg (slopeT e ((tagT L e g (β/2)).col j) X b)
    rw [tagged_energy] at hh
    exact nonneg_of_mul_nonneg_right hh (by norm_num : (0:ℝ) < 2)
  rw [aveT,← mul_div_assoc,div_le_iff₀ (sector_pos _ _ _ _)]
  linarith only [mul_le_mul_of_nonneg_right hb hv,mul_le_mul_of_nonneg_left h a.pos.le]

theorem Regime.end_cost (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) (hf : Slow β C μ f) (hh : Gentle β C h) :
    ipT e g β ((residual g β μ (mark e f))ᵀ * mark e h)
      ((residual g β μ (mark e f))ᵀ * mark e h) ≤ endCost D C k := by
  have hz := sector_pos L N g β
  have hv := a.tag_scaled e hl hb
  have ht := a.unit_trace e hl hb
  rw [aveT_col,form] at hv
  rw [ipT_one] at ht
  rw [ipT_sq]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    residual_mass e g a.warm.le hf hh ((tagT L e g (β/2)).col j)) hz.le).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,tag_sum_mass,add_div,
    mul_div_assoc,mul_div_assoc β,mul_div_assoc,endCost]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg C),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*C^2+8*C^4 by positivity)]

theorem Regime.end_plain (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) (hc : 1 ≤ C) (hf : Slow β C μ f) :
    ipT e g β (residual g β μ (mark e f))ᵀ
      (residual g β μ (mark e f))ᵀ ≤ endCost D C k := by
  simpa only [mark_one,Matrix.mul_one] using
    a.end_cost e hl hb hf (gentle_one L k hc)

theorem ipT_small {A B : Raw L N} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : ipT e g β A A ≤ r^2) (hb : ipT e g β B B ≤ s^2) :
    |ipT e g β A B| ≤ r*s := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr hs)).mp
  rw [sq_abs,mul_pow]
  exact (ipT_cs _ _ _ _ _).trans (mul_le_mul ha hb (ipT_nn _ _ _ _) (sq_nonneg _))

end Dilute
