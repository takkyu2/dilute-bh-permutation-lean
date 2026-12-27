module

public import Gas.Screen
public import Gas.WingRead

/-!
# A deterministic contact bound from time-averaged displacement
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem square_tilt {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    Real.exp (-(d/(4*R))) ≤ 64*R^2/d^2 := by
  have hp := show 0 ≤ d/(8*R) by positivity
  have he := pow_le_pow_left₀ hp (show d/(8*R) ≤ Real.exp (d/(8*R))
    by linarith only [Real.add_one_le_exp (d/(8*R))]) 2
  rw [sq (Real.exp _),← Real.exp_add,show d/(8*R)+d/(8*R)=d/(4*R) by ring] at he
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  field_simp at he
  rw [mul_comm R 4] at he
  linarith only [he]

theorem screen_tilt {h R : ℝ} (hR : 0 < R) (hh : R ≤ h)
    {x y : Site L} (hd : 0 < separation x y) (z : Site L) :
    halo (2*R) x z ≤ (64*R^2)*screen h (separation x y) *
      Real.exp (separation y z/(2*R)) := by
  let d := separation x y
  have hu : d/(4*h) ≤ d/(4*R) :=
    div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
  have hv : -(separation x z/(2*R)) ≤
      -(d/(4*R)) + -(d/(4*h)) + separation y z/(2*R) := by
    have he : d/(2*R) ≤ separation x z/(2*R) + separation y z/(2*R) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by
        unfold d; linarith only [sep_triangle x z y,sep_symm y z]) (by positivity)
    linarith only [he,hu,show d/(2*R) = 2*(d/(4*R)) by ring]
  apply (Real.exp_le_exp.mpr hv).trans
  rw [Real.exp_add,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [screen,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (square_tilt hd hR).trans_eq (by ring)
variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def spreadPrice (H : ℝ) (x y : z.Point) := 3200000*z.g*H*z.h*screen z.h (separation x y)

theorem spreadPrice_nn {H : ℝ} (hh : 0 ≤ H) (x y : z.Point) : 0 ≤ z.spreadPrice H x y :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) z.a.coupling.le) hh)
    z.a.hp.le) (screen_nn _ _)

theorem spreadPrice_symm (H : ℝ) (x y : z.Point) :
    z.spreadPrice H x y = z.spreadPrice H y x := by rw [spreadPrice,spreadPrice,sep_symm]

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem screen_price (i : z.Tick) (x : z.Point) (w : z.Path)
    (hd : 0 < separation x (z.tip i.1 w)) :
    z.price i x w ≤ (3200000*z.g*screen z.h (separation x (z.tip i.1 w))) *
        (z.motionCost i * z.motionAt i w) := by
  have hr := z.reach_pos i
  have he := (a.heat i x (z.reading i w)).trans (mul_le_mul_of_nonneg_left
    (screen_tilt hr (a.reach_cap i) hd (z.reading i w)) (by positivity))
  apply (mul_le_mul_of_nonneg_left he
    (div_nonneg (mul_nonneg z.a.coupling.le z.dt_nn) zero_le_two)).trans_eq
  unfold motionAt motionCost
  field_simp; ring

theorem screen_end (b : Bool) {H : ℝ} (x : z.Point) (w : z.Path)
    (hd : 0 < separation x (z.tip b w)) (hm : z.motion w ≤ H*z.h) :
    z.endPrice b x w ≤ z.spreadPrice H x (z.tip b w) := by
  have he := sum_le_sum (s:=univ) fun j _ => a.screen_price (b,j) x w hd
  simp only [← mul_sum] at he
  have hh : (∑ j : MomentPair z.n, z.motionCost (b,j)*z.motionAt (b,j) w) ≤ H*z.h := by
    apply le_trans _ hm
    conv_rhs => rw [motion,Fintype.sum_prod_type]
    exact single_le_sum (f:=fun t : Bool => ∑ j : MomentPair z.n, z.motionCost (t,j)*z.motionAt (t,j) w)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (z.motion_nn _) (Real.exp_pos _).le) (mem_univ b)
  apply he.trans
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (by norm_num) z.a.coupling.le) (screen_nn _ _))).trans_eq
    (by unfold spreadPrice;ring)

end Fine
end Trial

end Dilute
