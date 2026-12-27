module

public import Gas.WingGrid
public import Gas.TipTest

/-!
# Reading either half of a single path from its nearer endpoint
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def sourceAt (i : z.Tick) (x y : z.Point) := if i.1 then y else x
def targetAt (i : z.Tick) (x y : z.Point) := if i.1 then x else y

def motionAt (i : z.Tick) (w : z.Path) :=
  Real.exp (separation (z.tip i.1 w) (z.reading i w)/(2*z.reach i))
def motion (w : z.Path) := ∑ i, z.motionCost i * z.motionAt i w
def localTime (c : z.Point) (w : z.Path) :=
  ∑ i, z.tax i * halo (3*z.h) c (z.reading i w)
def price (i : z.Tick) (x : z.Point) (w : z.Path) :=
  z.g*z.dt/2 * walk z.L (z.delay i) x (z.reading i w)
def endPrice (b : Bool) (x : z.Point) (w : z.Path) :=
  ∑ j : MomentPair z.n, z.price (b,j) x w

theorem motion_ge (w : z.Path) : 0 ≤ z.motion w :=
  sum_nonneg fun _ _ => mul_nonneg (z.motion_nn _) (Real.exp_pos _).le

theorem price_nn (i : z.Tick) (x : z.Point) (w : z.Path) : 0 ≤ z.price i x w :=
  mul_nonneg (div_nonneg (mul_nonneg z.a.coupling.le z.dt_nn) zero_le_two)
    (walk_nonneg (z.delay_nn i) _ _)

theorem endPrice_nn (b : Bool) (x : z.Point) (w : z.Path) : 0 ≤ z.endPrice b x w :=
  sum_nonneg fun _ _ => z.price_nn _ _ _

def wingPeak (D : ℝ) := 5*D^3

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem read_near (x y : z.Point) (i : z.Tick) (f : z.Point → ℝ) :
    onePath z.S x y (fun w => f (z.reading i w)) =
      ∑ p, walk z.L (z.delay i) (z.sourceAt i x y) p * f p *
        walk z.L (2*tickSpan z.h D-z.delay i) (z.targetAt i x y) p := by
  rw [onePath_apply,a.single_read,Matrix.mul_apply]
  apply sum_congr rfl
  intro p _
  rw [mul_diagonal,walk_symm _ p y]
  cases hi : i.1 <;> simp only [before,after,sourceAt,targetAt,hi,ite_true,
    Bool.false_eq_true,ite_false]; ring

theorem read_upper (x y : z.Point) (i : z.Tick) {f : z.Point → ℝ} (hf : ∀ p, 0 ≤ f p) :
    onePath z.S x y (fun w => f (z.reading i w)) ≤
      (wingPeak D/z.h^3) * ∑ p, walk z.L (z.delay i) (z.sourceAt i x y) p * f p := by
  have hd := z.a.d0
  have hh := z.a.hp
  rw [a.read_near,mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_comm (wingPeak _ / _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (walk_nonneg (z.delay_nn _) _ _) (hf p))
  have ht : (z.h/D)^2 ≤ 2*tickSpan z.h D-z.delay i := by
    change tickSpan z.h D ≤ _
    linarith only [a.duration i]
  exact (heat_peak z.L (div_pos hh hd) ((div_le_self hh.le z.a.d1).trans z.a.fits) ht _ _).trans_eq
    (by unfold wingPeak;field_simp)

theorem motion_bound (x y : z.Point) :
    onePath z.S x y z.motion ≤ (wingPeak D/z.h^3) * (12*walkCost*z.h) := by
  have hd := z.a.d0
  have hh := z.a.hp
  have hm (i : z.Tick) :
      onePath z.S x y (z.motionAt i) ≤ wingPeak D/z.h^3 * walkCost := by
    let u := z.sourceAt i x y
    let f := fun p => Real.exp (separation u p/(2*z.reach i))
    have ht : ∀ w, z.S.src w = x → z.S.dst w = y → z.motionAt i w = f (z.reading i w) := by
      intro w hw hw'
      simp only [motionAt,f,u,sourceAt,tip,hw,hw']
    rw [onePath_support z.S x y ht]
    apply (a.read_upper x y i (f:=f) (fun _ => (Real.exp_pos _).le)).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold wingPeak;positivity)
    apply le_trans _ (tilt_window (z.reach_ge i) (z.delay_nn i)
      (by linarith only [z.reach_sq i,z.delay_nn i]) u)
    apply sum_le_sum
    intro p _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left
      (sep_nn _ _) (z.reach_pos _) (by linarith only [z.reach_pos i]))) (walk_nonneg (z.delay_nn _) _ _)
  unfold motion
  rw [Stat.sum_apply _ _ (fun i w => z.motionCost i * z.motionAt i w)]
  simp only [Stat.scale]
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (z.motion_nn i)).trans
  rw [← sum_mul]
  have := walkCost_pos
  exact (mul_le_mul_of_nonneg_right a.motion_sum
    (show 0 ≤ wingPeak D/z.h^3*walkCost by unfold wingPeak;positivity)).trans_eq (by ring)

theorem one_contact (x y : z.Point) (w : z.Path) :
    onePath z.S x y (fun u => z.S.cost u w) ≤
      (wingPeak D/z.h^3) * (z.endPrice false x w + z.endPrice true y w) := by
  let f := fun i p => sameSite p (z.reading i w)
  have he (i : z.Tick) : onePath z.S x y
      (fun u => z.g*z.dt/2 * f i (z.reading i u)) ≤
        (wingPeak D/z.h^3) * z.price i (z.sourceAt i x y) w := by
    have hv := a.read_upper x y i (f:=f i) (fun p => by unfold f sameSite;split <;> norm_num)
    simp only [f,sameSite,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at hv
    rw [Stat.scale,price,mul_left_comm (wingPeak _ / _)]
    exact mul_le_mul_of_nonneg_left hv (div_nonneg (mul_nonneg z.a.coupling.le z.dt_nn) zero_le_two)
  simp_rw [z.contact_sum _ w]
  rw [Stat.sum_apply _ _ (fun i u => z.g*z.dt/2 * f i (z.reading i u))]
  apply (sum_le_sum (s:=univ) (fun i _ => he i)).trans_eq
  rw [← mul_sum,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

end Fine
end Trial

end Dilute
