module

public import Gas.PathDeviations

/-!
# A common clock for both halves of an outward interval
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

abbrev Tick := Bool × MomentPair z.n
abbrev Point := Site z.L

def tip (b : Bool) (w : z.Path) := if b then z.S.dst w else z.S.src w
def tips (b : Bool) (w : z.Paths) : z.X := z.tip b ∘ w
def reading (i : z.Tick) (w : z.Path) := readAt z.L i.2 (if i.1 then w.2 else w.1)
def delay (i : z.Tick) : ℝ := (if i.1 then z.n-instant i.2 else instant i.2 : ℕ)*z.dt
def before (i : z.Tick) := if i.1 then 2*tickSpan z.h D-z.delay i else z.delay i
def after (i : z.Tick) := if i.1 then z.delay i else 2*tickSpan z.h D-z.delay i
def reach (i : z.Tick) := Real.sqrt (1+z.delay i)
def Fine : Prop := 0 < z.n ∧ z.dt ≤ 1/4

theorem fine_mesh (D : ℝ) : ∀ᶠ z in experiments D, z.Fine := mesh_fine D

theorem dt_nn : 0 ≤ z.dt := div_nonneg z.a.span_pos.le (Nat.cast_nonneg _)
theorem delay_nn (i : z.Tick) : 0 ≤ z.delay i := mul_nonneg (Nat.cast_nonneg _) z.dt_nn
theorem reach_ge (i : z.Tick) : 1 ≤ z.reach i :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (z.delay_nn _))
theorem reach_pos (i : z.Tick) : 0 < z.reach i := zero_lt_one.trans_le (z.reach_ge _)
theorem reach_sq (i : z.Tick) : z.reach i^2 = 1+z.delay i :=
  Real.sq_sqrt (add_nonneg zero_le_one (z.delay_nn _))

theorem contact_sum (w u : z.Path) :
    z.S.cost w u = ∑ i : z.Tick, z.g*z.dt/2 * sameSite (z.reading i w) (z.reading i u) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [S,wing,two,Segment.link,fee_sum,reading,dt]

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem span : z.n*z.dt = tickSpan z.h D := mul_div_cancel₀ _
  (Nat.cast_ne_zero.mpr a.1.ne')

theorem duration (i : z.Tick) : z.delay i ≤ tickSpan z.h D := by
  rw [← a.span]
  apply mul_le_mul_of_nonneg_right _ z.dt_nn
  apply Nat.cast_le.mpr
  split
  · exact Nat.sub_le _ _
  exact instant_le _

theorem reach_cap (i : z.Tick) : z.reach i ≤ z.h := by
  apply le_of_sq_le_sq _ z.a.hp.le
  rw [reach_sq]
  linarith only [a.duration i,z.a.span_min,z.a.span_cap]

theorem heat (i : z.Tick) (x y : z.Point) :
    walk z.L (z.delay i) x y ≤
      100000/(z.reach i)^3 * halo (2*z.reach i) x y := by
  have hr := z.reach_pos i
  have he : 2*(1/(2*z.reach i)) = 1/z.reach i := by field_simp
  have hd := z.reach_sq i
  have hx := heat_decay (z.delay_nn i) hr hd.le ((a.reach_cap i).trans z.a.fits)
    (a:=1/(2*z.reach i)) (by positivity)
    (by rw [he];exact div_le_self zero_le_one (z.reach_ge _))
    (by rw [he,one_div,inv_mul_cancel₀ hr.ne']) (by linarith only [hd]) x y
  rwa [one_div,inv_mul_eq_div] at hx

theorem wing_free : z.S.single (fun _ => 1) = walk z.L (2*tickSpan z.h D) :=
  wing_single _ _ _ _ a.1

theorem single_read (i : z.Tick) (f : z.Point → ℝ) :
    z.S.single (fun w => f (z.reading i w)) =
      walk z.L (z.before i)*diagonal f*walk z.L (z.after i) := by
  let T := slice z.L z.a.coupling.le z.dt_nn z.n
  obtain ⟨b,j⟩ := i
  have hx := instant_le j
  have he : (((z.n-instant j:ℕ):ℝ)*z.dt) = tickSpan z.h D - instant j*z.dt := by
    rw [Nat.cast_sub hx,sub_mul,a.span]
  cases b
  · have hh := T.link_single T (fun u => f (readAt z.L j u)) (fun _ => 1)
    simp only [mul_one,T] at hh
    change (T.link T).single (fun w => f (readAt z.L j w.1)) = _
    rw [hh,tip_read z.a.coupling.le z.dt_nn j f,slice_single,Matrix.mul_assoc
      (_*_ ),← walk_add,he,a.span]
    simp only [before,after,delay,Bool.false_eq_true,ite_false]
    rw [show tickSpan z.h D-instant j*z.dt+tickSpan z.h D =
      2*tickSpan z.h D-instant j*z.dt by ring]
  have hh := T.link_single T (fun _ => 1) (fun u => f (readAt z.L j u))
  simp only [one_mul,T] at hh
  change (T.link T).single (fun w => f (readAt z.L j w.2)) = _
  rw [hh,tip_read z.a.coupling.le z.dt_nn j f,slice_single,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← walk_add,he,a.span]
  simp only [before,after,delay,ite_true,he]
  rw [show 2*tickSpan z.h D - (tickSpan z.h D-instant j*z.dt) =
    tickSpan z.h D + instant j*z.dt by ring]

end Fine

end Trial

end Dilute
