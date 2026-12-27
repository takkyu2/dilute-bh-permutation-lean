module

public import Gas.WingTime

/-!
# One-face tests and large displacements
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def walkCost := 6*Real.exp 12
theorem walkCost_pos : 0 < walkCost := by unfold walkCost;positivity

theorem tilt_window {t r : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hu : t ≤ 2*r^2) (x : Site L) :
    (∑ y, walk L t x y * Real.exp (separation x y/r)) ≤ walkCost := by
  have hp := zero_lt_one.trans_le hr
  have he := heat_tilt ht (show |1/r| ≤ 1 from by
    rw [abs_of_pos (by positivity)];exact div_le_self zero_le_one hr) x
  simp only [one_div,inv_mul_eq_div] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rw [inv_pow]
  field_simp
  linarith only [hu]

namespace Trial
variable {D : ℝ} (z : Trial D) {A M : ℝ}

theorem tilt_start {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2*z.h^2) (c : z.Point) :
    (∑ y, walk z.L t c y * Real.exp (separation c y/z.h)) ≤ walkCost :=
  tilt_window (z.a.d1.trans z.a.h1) ht hu c

theorem field_spread (c x y : z.Point) (hx : separation c x ≤ A*z.h) :
    spread z.h c x * spread z.h c y * (halo (2*z.h) x y)⁻¹ ≤
    Real.exp (A/4) * Real.exp (separation x y/z.h) := by
  have hh := z.a.hp
  rw [spread,spread,halo,← Real.exp_neg,neg_neg,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith only [hx,sep_triangle c x y,sep_nn x y]

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

omit a in
theorem outer_sum (c x : z.Point) (hx : separation c x ≤ A*z.h)
    (hm : 0 ≤ M) {f : z.Point → ℝ}
    (hf : ∀ y, f y ≤ M * Real.exp (separation x y/(2*z.h))) :
    (∑ y, spread z.h c x * spread z.h c y *
      (f y * walk z.L (2*tickSpan z.h D) x y)) ≤ M*Real.exp (A/4)*walkCost := by
  have ht := z.a.span_pos
  have ht' : 0 ≤ 2*tickSpan z.h D := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (z.tilt_start ht'
    (by linarith only [z.a.span_cap,ht]) x) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  have hp := walk_nonneg ht' x y
  have hh := z.field_spread c x y hx
  rw [halo,Real.exp_neg,inv_inv] at hh
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf y) hp)
    (mul_nonneg (spread_pos _ _ _).le (spread_pos _ _ _).le)).trans
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hm hp)]

theorem free_tip (c : z.Point) (b : Bool) (I : Finset z.Point)
    (hi : ∀ x ∈ I, separation c x ≤ A*z.h) (hm : 0 ≤ M) {f : z.Point → z.Point → ℝ}
    (hf : ∀ x y, f x y ≤ M * Real.exp (separation x y/(2*z.h))) :
    z.freeCost c (fun w => flag (z.tip b w ∈ I)*f (z.tip b w) (z.tip (!b) w)) ≤
      I.card * (M * Real.exp (A/4) * walkCost) := by
  let Q := (fun x y => flag (x ∈ I)*f x y)
  let T := walk z.L (2*tickSpan z.h D)
  have he (x y) : onePath z.S x y
      (fun w => flag (z.tip b w ∈ I)*f (z.tip b w) (z.tip (!b) w)) =
      if b then Q y x * T y x else Q x y * T x y := by
    let u := if b then Q y x else Q x y
    have h : ∀ w, z.S.src w = x → z.S.dst w = y →
        flag (z.tip b w ∈ I)*f (z.tip b w) (z.tip (!b) w) = u * 1 := by
      intro w h₁ h₂
      cases b <;> simp [tip,Q,u,h₁,h₂]
    rw [onePath_support z.S x y h,Stat.scale,onePath_apply,a.wing_free]
    simp only [u,T]
    split <;> first | exact congrArg _ (walk_symm _ x y) | rfl
  have hb : z.freeCost c (fun w => flag (z.tip b w ∈ I)*f (z.tip b w) (z.tip (!b) w)) =
      ∑ x, ∑ y, spread z.h c x * spread z.h c y * (Q x y * T x y) := by
    simp only [freeCost,feeMean,LinearMap.coe_mk,AddHom.coe_mk,he]
    cases b
    · exact sum_comm
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [ite_true,mul_comm (spread z.h c y) (spread z.h c x)]
  rw [hb]
  have h1 : (∑ x, ∑ y, spread z.h c x * spread z.h c y * (Q x y * T x y)) =
      ∑ x ∈ I, ∑ y, spread z.h c x * spread z.h c y * (f x y * T x y) := by
    symm
    conv_lhs => rw [show I = univ.filter (fun x => x ∈ I) by ext; simp,sum_filter]
    simp only [Q,flag,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,ite_sum_zero]
  rw [h1]
  exact (sum_le_sum fun x hx => outer_sum (z:=z) c x (hi x hx) hm (hf x)).trans_eq
    (by simp)
end Fine
end Trial

end Dilute
