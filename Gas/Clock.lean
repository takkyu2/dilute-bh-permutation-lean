module

public import Gas.Equilibrium

/-!
# A uniform time step and a truncated terminal interval
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g t β : ℝ}

def clock (t : ℝ) (n : ℕ) := t / n
def steps (t β : ℝ) (n : ℕ) := ⌊β / clock t n⌋₊

theorem clock_lim (t : ℝ) : Tendsto (clock t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem clock_control (ht : 0 < t) (hb : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    (steps t β n : ℝ) * clock t n ≤ β ∧
    β - clock t n ≤ (steps t β n : ℝ) * clock t n := by
  have hp : 0 < clock t n := div_pos ht (Nat.cast_pos.mpr hn)
  have hf := Nat.floor_le (div_nonneg hb hp.le)
  have hg := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (β / clock t n))
  exact ⟨(le_div_iff₀ hp).mp hf, by unfold steps; linarith⟩

theorem steps_lim (ht : 0 < t) (hb : 0 ≤ β) :
    Tendsto (fun n => (steps t β n : ℝ) * clock t n) atTop (𝓝 β) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (clock_lim t).const_sub β) tendsto_const_nhds ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun _ hn => (clock_control ht hb hn).2
  exact (eventually_gt_atTop 0).mono fun _ hn => (clock_control ht hb hn).1

theorem steps_ge (ht : 0 < t) (hb : 2*t ≤ β) {n : ℕ} (hn : 0 < n) :
    n + n ≤ steps t β n := by
  have hp : 0 < clock t n := div_pos ht (Nat.cast_pos.mpr hn)
  apply Nat.le_floor
  rw [le_div_iff₀ hp, Nat.cast_add,add_mul,clock,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  linarith

theorem half_eventual (hL : 16 ≤ side L) :
    ∀ᶠ n in atTop, Half L n (clock (side L^2/2) n) := by
  have hs := side_pos L
  filter_upwards [eventually_gt_atTop 0, (clock_lim (side L^2/2)).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/16 by norm_num))] with n hn he
  exact ⟨hL, div_pos (by positivity) (Nat.cast_pos.mpr hn),he.le,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'⟩

def approx (L N : ℕ) (g t β : ℝ) (n : ℕ) :=
  micro L N g (clock t n) ^ steps t β n

theorem approx_lim (L N : ℕ) (hg : 0 ≤ g) (ht : 0 < t) (hb : 0 < β) :
    MatLimit (approx L N g t β) (paths L N g β) := by
  intro X Y
  have he := pathGen_symm L N g
  have hf := thermal_left he 0
  rw [evolution_zero,Matrix.mul_one] at hf
  have hw : Tendsto (fun n => paths L N g (steps t β n * clock t n) X Y)
      atTop (𝓝 (paths L N g β X Y)) :=
    (thermal_left he β X Y).continuousAt.tendsto.comp (steps_lim ht hb.le)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := ε*t/(2*β)
  have hp : 0 < b := by unfold b; positivity
  have hh : ∀ᶠ n : ℕ in atTop, ∀ k l,
      |(n:ℝ) * (micro L N g (clock t n) k l - paths L N g (clock t n) k l)| < b := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    have hl := (tangent_mesh (micro_deriv L N g k l) (hf k l)
      (by rw [micro_zero,evolution_zero]) ht).abs
    rw [abs_zero] at hl
    exact hl.eventually (eventually_lt_nhds hp)
  filter_upwards [hh, eventually_gt_atTop 0, Metric.tendsto_nhds.mp hw _ (half_pos hε)]
    with n hn hpos hs
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hpos
  have hu k l : |micro L N g (clock t n) k l - paths L N g (clock t n) k l| ≤ b/n := by
    rw [le_div_iff₀ h,mul_comm,← abs_of_pos h,← abs_mul]
    exact (hn k l).le
  have hc : 0 ≤ clock t n := (div_pos ht h).le
  have hv := subkernel_diff (micro_sub hg hc)
    (D := paths L N g (clock t n)) (by rw [paths_symm]; exact paths_sub hg hc)
    (by positivity) hu (steps t β n) X Y
  unfold paths at hv
  rw [thermal_pow he] at hv
  refine (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt ?_ hs |>.trans_eq (add_halves ε))
  rw [Real.dist_eq]
  apply hv.trans
  calc
    _ = ε/(2*β) * (steps t β n * clock t n) := by unfold b clock;ring
    _ ≤ ε/(2*β) * β := mul_le_mul_of_nonneg_left (clock_control ht hb.le hpos).1 (by positivity)
    _ = _ := by field_simp

end Dilute
