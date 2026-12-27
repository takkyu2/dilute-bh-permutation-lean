module

public import Gas.WindowData
public import Gas.SwapNorm

/-!
# Elementary envelopes for the dependence on the diffusion scale
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Cap

variable {x y t : ℝ} {i j d : ℕ}

theorem grow (ht : 2 ≤ t) (h : x ≤ t^i) (hi : i ≤ d) : x ≤ t^d :=
  h.trans (pow_le_pow_right₀ (by linarith) hi)

theorem add (ht : 2 ≤ t) (hx : x ≤ t^i) (hy : y ≤ t^j) (h : max i j + 1 ≤ d) :
    x+y ≤ t^d := by
  have hn : 0 < t := by linarith
  apply grow ht _ h
  rw [pow_succ]
  refine (add_le_add (grow ht hx (le_max_left i j)) (grow ht hy (le_max_right i j))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem mul (ht : 2 ≤ t) (hx : x ≤ t^i) (hy : y ≤ t^j) (h0 : 0 ≤ x) (h : i+j ≤ d) :
    x*y ≤ t^d := by
  have : 0 < t := by linarith
  refine grow ht ?_ h
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left hy h0).trans (mul_le_mul_of_nonneg_right hx (by positivity))

theorem base (h : x ≤ t) : x ≤ t^1 := by simpa

theorem power (ht : 2 ≤ t) (hx : x ≤ t^i) (h0 : 0 ≤ x) (m : ℕ) (h : i*m ≤ d) :
    x^m ≤ t^d := by
  refine grow ht ?_ h
  rw [pow_mul];exact pow_le_pow_left₀ h0 hx _

theorem exp_power {D : ℝ} (hD : 4096 ≤ D) :
    4096 ≤ Real.exp (D^37) ∧ D ≤ Real.exp (D^37) ∧ Real.exp 64 ≤ Real.exp (D^37) := by
  have he := le_self_pow₀ (by linarith : 1 ≤ D) (by decide : 37 ≠ 0)
  have h := Real.add_one_le_exp (D^37)
  exact ⟨by linarith,by linarith,Real.exp_le_exp.mpr (by linarith)⟩

variable {D : ℝ}

theorem floor_inv (hd : 4096 ≤ D) (ht : 4096 ≤ t) (he : Real.exp (D^37) ≤ t) :
    (heatFloor D)⁻¹ ≤ t^6 := by
  have ht' : 2 ≤ t := by linarith
  have hD := le_self_pow₀ (by linarith : 1 ≤ D) (by decide : 37 ≠ 0)
  have hp : 4 / Real.exp (-D) ≤ t^2 := by
    rw [Real.exp_neg,div_inv_eq_mul]
    exact mul ht' (base (by linarith : 4 ≤ t))
      (base ((Real.exp_le_exp.mpr hD).trans he)) (by norm_num) le_rfl
  rw [heatFloor,← inv_pow,inv_div]
  exact power ht' hp (by positivity) 3 le_rfl

theorem clock_bounds (hd : 4096 ≤ D) (ht : 4096 ≤ t) (he : Real.exp (D^37) ≤ t)
    (hD : D ≤ t) (hx : Real.exp 64 ≤ t) :
    ceiling D 7 ≤ t^40 ∧ lossFactor D ≤ t^40 := by
  have ht' : 2 ≤ t := by linarith
  have hp : 0 < D := by linarith
  have h0 := floor_inv hd ht he
  have h1 : (6*D)^3 ≤ t^6 :=
    power ht' (mul ht' (base (by linarith : 6 ≤ t)) (base hD) (by norm_num) (d:=2) le_rfl)
      (by positivity) 3 le_rfl
  have h2 : bridgeFactor D ≤ t^12 := by
    rw [bridgeFactor,div_eq_mul_inv]
    exact mul ht' h1 h0 (by positivity) le_rfl
  have h3 : inflation D ≤ t^13 :=
    mul ht' (power ht' h1 (by positivity) 2 (d:=12) le_rfl)
      (base ((Real.exp_le_exp.mpr (by linarith [show 0 ≤ D^37 by positivity] :
        D^37/2 ≤ D^37)).trans he)) (by positivity) le_rfl
  have h4 : integratedCap D (inflation D) 7 ≤ t^17 := by
    have hu := mul ht' h3 (base hD) (inflation_pos hp).le (d:=14) le_rfl
    have hv := add ht' (base hx) (base ht') (d:=2) le_rfl
    have hw := mul ht' hu hv (mul_nonneg (inflation_pos hp).le hp.le) (d:=16) le_rfl
    have hb : 4*((7:ℕ)+5:ℝ) ≤ t := by norm_num;linarith
    exact add ht' hw (mul ht' (base hb)
      (mul ht' (base ht') (base hD) zero_le_two (d:=2) le_rfl) (by positivity)
      (d:=3) le_rfl) (by decide)
  have hc := bridgeFactor_pos hp
  have h5 : rowCap D (inflation D) 7 ≤ t^40 := mul ht' h2
    (add ht' h4 h4 (d:=18) le_rfl) hc.le (by decide)
  have h6 : 2*bridgeFactor D*D ≤ t^40 := mul ht'
    (mul ht' (base ht') h2 zero_le_two (d:=13) le_rfl) (base hD) (by positivity) (by decide)
  refine ⟨max_le (grow ht' (base ht') (by decide)) (max_le (grow ht' h0 (by decide))
    (max_le (grow ht' h1 (by decide)) (max_le h6 h5))),?_⟩
  exact mul ht' h2 (mul ht' (base (by linarith : 16 ≤ t)) (base hD) (by norm_num)
    (d:=2) le_rfl) hc.le (by decide)

end Cap

end Dilute
