module

public import Gas.WingTime

/-!
# Grid bounds for contact and for a time-averaged displacement test
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem sqrt_step {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hv : 0 ≤ v) :
    t/Real.sqrt (1+v) ≤ 3*Real.sqrt (1+(v+t))-3*Real.sqrt (1+v) := by
  let a := Real.sqrt (1+v)
  let b := Real.sqrt (1+(v+t))
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;positivity
  have he : a^2 = 1+v := Real.sq_sqrt (by positivity)
  have hf : b^2 = 1+(v+t) := Real.sq_sqrt (by positivity)
  have hh : b ≤ 2*a := le_of_sq_le_sq (by nlinarith only [he,hf,ht',hv]) (by positivity)
  have hl : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ ha]
  change t ≤ (3*b-3*a)*a
  linarith only [he,hf,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hl)]

theorem sqrt_grid {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (n : ℕ) :
    ∑ i : Fin n, t / Real.sqrt (1+i.val*t) ≤ 3*Real.sqrt (1+n*t) := by
  let f (i : ℕ) := 3*Real.sqrt (1+i*t)
  rw [Fin.sum_univ_eq_sum_range (fun i => t / Real.sqrt (1+i*t))]
  have h (i : ℕ) : t / Real.sqrt (1+i*t) ≤ f (i+1)-f i := by
    unfold f
    rw [Nat.cast_succ,add_mul,one_mul]
    exact sqrt_step ht ht' (by positivity)
  apply (sum_le_sum (s:=range n) fun i _ => h i).trans
  rw [Finset.sum_range_sub]
  exact sub_le_self _ (by unfold f;positivity)
variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def tax (i : z.Tick) := z.g*z.dt/2 * (rho z.L z.N + 1/z.reach i^3)
def motionCost (i : z.Tick) := z.dt/z.reach i

theorem tax_nn (i : z.Tick) : 0 ≤ z.tax i :=
  mul_nonneg (div_nonneg (mul_nonneg z.a.coupling.le z.dt_nn) zero_le_two) (add_nonneg z.a.ρ.le (one_div_nonneg.mpr (pow_nonneg (z.reach_pos i).le 3)))

theorem motion_nn (i : z.Tick) : 0 ≤ z.motionCost i := div_nonneg z.dt_nn (z.reach_pos _).le

theorem grid_majorant (f : ℝ → ℝ) (hf : ∀ u v, 0 ≤ u → u ≤ v → f v ≤ f u) :
    ∑ i, f (z.delay i) ≤ 4 * ∑ j : Fin z.n, f (j.val*z.dt) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [delay,ite_true,Bool.false_eq_true,ite_false]
  rw [reflected_quadrature (fun i => f (i*z.dt))]
  have hh := mesh_quadrature (n:=z.n) (fun i => f (i*z.dt)) (by
    intro i j hij
    exact hf _ _ (mul_nonneg (Nat.cast_nonneg _) z.dt_nn)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) z.dt_nn))
  linarith only [hh]

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem tax_sum : (∑ i, z.tax i) ≤ 10*D := by
  have ht := z.dt_nn
  have hg := z.a.coupling
  have h1 := z.grid_majorant (fun v => z.dt * transient v) (fun _ _ hu hv =>
    mul_le_mul_of_nonneg_left (transient_anti hu hv) ht)
  have h2 := transient_grid (u:=0) le_rfl ht a.2 z.n
  simp only [zero_add,add_zero,Real.sqrt_one,div_one] at h2
  have he (i : z.Tick) : z.tax i =
      z.g*rho z.L z.N*z.dt/2 + z.g/2 * (z.dt * transient (z.delay i)) := by
    rw [tax,pow_succ (z.reach i) 2,z.reach_sq,transient,reach]
    ring
  have hs : z.g*rho z.L z.N*tickSpan z.h D ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left z.a.span_cap z.a.u0.le,z.a.identity]
  have hh : (∑ _i : z.Tick, z.g*rho z.L z.N*z.dt/2) =
      2*(z.g*rho z.L z.N*tickSpan z.h D) := by
    unfold Tick MomentPair
    rw [← a.span,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast;ring
  simp only [he,sum_add_distrib,hh,← mul_sum]
  simp only [← mul_sum] at h1 h2
  linarith only [hs,z.a.bounded,z.a.d1,mul_le_mul_of_nonneg_left h1 hg.le,
    mul_le_mul_of_nonneg_left h2 hg.le]

theorem motion_sum : (∑ i, z.motionCost i) ≤ 12*z.h := by
  have he := z.grid_majorant (fun v => z.dt/Real.sqrt (1+v)) (fun _ _ hu hv =>
    div_le_div_of_nonneg_left z.dt_nn (by positivity) (Real.sqrt_le_sqrt (by linarith only [hv])))
  have hh := sqrt_grid z.dt_nn a.2 z.n
  rw [a.span] at hh
  have h1 : Real.sqrt (1+tickSpan z.h D) ≤ z.h := Real.sqrt_le_iff.mpr
    ⟨z.a.hp.le,by linarith only [z.a.span_min,z.a.span_cap]⟩
  apply he.trans
  linarith only [hh,h1]

end Fine
end Trial

end Dilute
