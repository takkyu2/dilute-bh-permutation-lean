module

public import Gas.PriceSum
public import Gas.Quiet
public import Gas.MotionTest

/-!
# Restricted path weights in a fixed exterior
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A M H : ℝ}

def ray (x y : z.Point) (H : ℝ) (w : z.Paths) (F : Finset (Fin z.N)) (u : z.Path) :=
  z.h^3 * z.S.trialPath (fun _ => 1) x y u * flag (z.motion u ≤ H*z.h) *
    Real.exp (-(∑ i ∈ F, z.S.cost u (w i)))

theorem ray_nn (x y : z.Point) (H : ℝ) (w : z.Paths) (F : Finset (Fin z.N)) (u) :
    0 ≤ z.ray x y H w F u := by
  have hh := z.a.hp
  have hu : 0 ≤ z.S.trialPath (fun _ => 1) x y u := by
    rw [Segment.trialPath]
    split
    · simpa using z.S.nonneg u
    exact le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hh.le _) hu)
    (flag_nn _)) (Real.exp_pos _).le

theorem ray_support {x y : z.Point} {w : z.Paths} {F : Finset (Fin z.N)} {u}
    (hu : z.ray x y H w F u ≠ 0) :
    z.S.src u = x ∧ z.S.dst u = y ∧ z.motion u ≤ H*z.h := by
  simp only [ray,Segment.trialPath,flag] at hu
  split_ifs at hu <;> simp at hu
  grind

theorem ray_le (x y : z.Point) (H : ℝ) (w : z.Paths) (F : Finset (Fin z.N)) (u) :
    z.ray x y H w F u ≤ z.h^3*z.S.trialPath (fun _ => 1) x y u := by
  have h : 0 ≤ z.h^3*z.S.trialPath (fun _ => 1) x y u := by
    apply mul_nonneg (pow_nonneg z.a.hp.le _)
    rw [Segment.trialPath]
    split
    · simpa using z.S.nonneg u
    exact le_rfl
  exact (mul_le_of_le_one_right (mul_nonneg h (flag_nn _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (sum_nonneg fun _ _ => z.S.repels _ _)))).trans (mul_le_of_le_one_right h (flag_le _))

theorem ray_apply (x y : z.Point) (H : ℝ) (w : z.Paths) (F : Finset (Fin z.N))
    (f : z.Path → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ u, z.ray x y H w F u * f u) ≤ z.h^3*onePath z.S x y f := by
  apply (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (z.ray_le x y H w F u) (hf u)).trans_eq
  change _ = z.h^3 * ∑ u, f u * z.S.trialPath (fun _ => 1) x y u
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem ray_upper (x y : z.Point) (H : ℝ) (w : z.Paths) (F) :
    ∑ u, z.ray x y H w F u ≤ wingPeak D := by
  have he := z.ray_apply x y H w F (fun _ => 1) (fun _ => zero_le_one)
  simp only [onePath_apply,a.wing_free,mul_one] at he
  have hd := z.a.d0
  have hh := z.a.hp
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (heat_peak z.L (div_pos hh hd)
    ((div_le_self hh.le z.a.d1).trans z.a.fits) (show tickSpan z.h D ≤ 2*tickSpan z.h D
      by linarith only [z.a.span_pos]) x y) (pow_nonneg hh.le _)).trans_eq
  unfold wingPeak;field_simp

theorem ray_meets {x y : z.Point} {u : z.Path} (w : z.Paths) (F)
    (hx : 0 < separation x (z.S.src u)) (hy : 0 < separation y (z.S.dst u))
    (hu : z.motion u ≤ H*z.h) :
    (∑ v, z.ray x y H w F v * z.S.cost v u) ≤
      wingPeak D * (z.spreadPrice H x (z.S.src u) + z.spreadPrice H y (z.S.dst u)) := by
  have hh := z.a.hp
  apply (z.ray_apply x y H w F _ (fun _ => z.S.repels _ _)).trans
  apply (mul_le_mul_of_nonneg_left (a.one_contact x y u) (pow_nonneg hh.le 3)).trans
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 3 hh.ne')]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (a.screen_end false x u hx hu) (a.screen_end true y u hy hu))
    (wingPeak_pos z.a.d0).le

end Fine

end Trial

end Dilute
