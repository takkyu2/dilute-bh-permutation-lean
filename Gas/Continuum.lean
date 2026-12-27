module

public import Gas.Theta

/-!
# Dominated convergence on integer frequencies with both parities of the side
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {l : ℕ → ℕ} {t : ℕ → ℝ} {u : ℝ}

theorem side_infty (hl : Tendsto l atTop atTop) : Tendsto (fun n => side (l n)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.comp hl)
  intro i;change (l i:ℝ) ≤ (l i:ℝ)+3;linarith

theorem sinc_e (L : ℕ) (z : ℤ) : side L^2 * oneE (L := L) z =
    4 * Real.pi^2 * (z:ℝ)^2 * Real.sinc (Real.pi * z / side L)^2 := by
  have he (x : ℝ) : Real.sin x = x * Real.sinc x := by
    by_cases h : x = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  have := side_pos L
  rw [oneE_cast,he]
  field_simp

theorem modeZ_limit (hl : Tendsto l atTop atTop) (ht : Tendsto t atTop (𝓝 u)) (z : ℤ) :
    Tendsto (fun n => modeZ (l n) (t n) z) atTop (𝓝 (gaussian (4*Real.pi^2*u) z)) := by
  have he := (Real.continuous_sinc.tendsto 0).comp
    ((side_infty hl).const_div_atTop (Real.pi*z))
  rw [Real.sinc_zero] at he
  have hu := (ht.neg.mul ((he.pow 2).const_mul (4*Real.pi^2*(z:ℝ)^2))).rexp
  rw [one_pow,mul_one,show -u * (4 * Real.pi ^ 2 * (z:ℝ) ^ 2) =
    -(4*Real.pi^2*u)*(z:ℝ)^2 by ring] at hu
  apply hu.congr'
  filter_upwards [hl.eventually (eventually_ge_atTop (2*z.natAbs))] with n hn
  have hm : (z : CircleIndex (l n)).valMinAbs = z := by
    rw [ZMod.valMinAbs_spec,Set.mem_Ioc];exact ⟨rfl,by omega⟩
  rw [modeZ,ite_eq_left hm,sinc_e]
  rfl

theorem trace_limit (hl : Tendsto l atTop atTop)
    (ht : Tendsto (fun n => t n / side (l n)^2) atTop (𝓝 u)) (hu : 0 < u) :
    Tendsto (fun n => traceOne (l n) (t n)) atTop (𝓝 (theta u)) := by
  rw [theta_product hu]
  simp only [traceZ]
  apply Tendsto.pow
  refine tendsto_tsum_of_dominated_convergence (gaussian_sum
    (show 0 < 16*(u/2) by positivity)) (modeZ_limit hl ht) ?_
  filter_upwards [ht.eventually (eventually_gt_nhds (half_lt_self hu))] with n hn
  exact modeZ_bound (half_pos hu) hn.le _

end Dilute
