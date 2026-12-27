module

public import Gas.Residual

/-!
# Energy control of both thermal endpoint errors
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem two_sq_bound (u v : ℝ) : (u-v)^2 ≤ 2*u^2 + 2*v^2 := by
  nlinarith [sq_nonneg (u+v)]

variable (e : Slots N k) {C β μ : ℝ} {f h : Config L k → ℝ}

theorem slope_mark (hb : 0 ≤ β) (hh : Gentle β C h) (v : Config L N → ℝ) (X : Config L N) :
    β * (∑ a, slopeT e (mark e h *ᵥ v) X a ^ 2) ≤
      2*C*v X^2 + 2*C*(β * ∑ a, slopeT e v X a ^ 2) := by
  have ha (a : StepSet k) :
      slopeT e (mark e h *ᵥ v) X a ^ 2 ≤
      2 * slope h (tags e X) a ^ 2 * v X ^ 2 + 2*C*slopeT e v X a ^ 2 := by
    let y := jump (tags e X) a.1 a.2
    have he : slopeT e (mark e h *ᵥ v) X a =
        slope h (tags e X) a * v X - -(h y * slopeT e v X a) := by
      simp only [slopeT,slope,mark_apply,tags_jump,y]
      ring
    rw [he]
    refine (two_sq_bound _ _).trans ?_
    rw [neg_sq,mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (hh.size y) (sq_nonneg (slopeT e v X a))]
  have hs := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun a _ => ha a) hb
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right (hh.grad (tags e X)) (sq_nonneg (v X))]

theorem residual_point (g : ℝ) (hb : 0 ≤ β) (hf : Slow β C μ f)
    (v : Config L N → ℝ) (X : Config L N) :
    (((residual g β μ (mark e f))ᵀ *ᵥ v) X)^2 ≤
      2*C*(β * ∑ a, slopeT e v X a ^ 2) + 8*C^3 * v X^2 := by
  rw [residual_adj e g hf]
  refine (two_sq_bound _ _).trans (add_le_add ?_ ?_)
  · have h := mul_le_mul_of_nonneg_left
      (sum_mul_sq_le_sq_mul_sq univ (slope f (tags e X)) (slopeT e v X)) (sq_nonneg β)
    have hu := mul_le_mul_of_nonneg_right (hf.grad (tags e X))
      (mul_nonneg hb (sum_nonneg (s := univ) fun a _ => sq_nonneg (slopeT e v X a)))
    rw [mul_pow]
    linarith only [h,hu]
  have hm := pow_le_pow_left₀ (mul_nonneg hb hf.nn) hf.low 2
  have hh := mul_le_mul hm (hf.size (tags e X)) (sq_nonneg _) (sq_nonneg _)
  simp only [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (v X))]

theorem residual_mass (g : ℝ) (hb : 0 ≤ β) (hf : Slow β C μ f)
    (hh : Gentle β C h) (v : Config L N → ℝ) :
    BH.mass (((residual g β μ (mark e f))ᵀ * mark e h) *ᵥ v) ≤
      8*C^2*(β * (v ⬝ᵥ tagK L e *ᵥ v)) + (4*C^2+8*C^4)*BH.mass v := by
  have hc := (mul_nonneg hb hf.nn).trans hf.low
  have ht (X : Config L N) :
      (((residual g β μ (mark e f))ᵀ *ᵥ mark e h *ᵥ v) X)^2 ≤
      4*C^2*(β * ∑ a, slopeT e v X a ^ 2) + (4*C^2+8*C^4)*v X^2 := by
    have h1 := residual_point e g hb hf (mark e h *ᵥ v) X
    rw [mark_apply,mul_pow] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left (slope_mark e hb hh v X) hc,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh.size (tags e X))
        (sq_nonneg (v X))) (pow_nonneg hc 3)]
  rw [← mulVec_mulVec]
  refine (sum_le_sum fun X _ => ht X).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,tagged_energy,← mul_sum,BH.mass]
  ring

end Dilute
