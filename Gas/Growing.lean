module

public import Gas.SwapScale
public import Gas.CapSlope
public import Gas.WindowData

/-!
# Tagged permutations with growing diffusion and coupling parameters
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D g β : ℝ}

theorem Regime.swap_window (a : Regime L N g β D)
    (hN : Real.exp (Real.exp (D^38)) ≤ N) (hr : rho L N ≤ 2)
    (s : Switch N) : (∑ π, |law L N g β (π*s.flip) - law L N g β π|) ≤ 70/D := by
  obtain ⟨hD,hA,hT,hn⟩ := Cap.bounds a.big
  have h5 := hn.trans hN
  have ht : 4 ≤ Cap.envelope D := by linarith only [hD,a.big]
  obtain ⟨hk,_,hk'⟩ := scale_ceil ht h5
  obtain ⟨b,hb⟩ := a.regular (scale_large a.big hN hr) 7
  have hp := side_pos L
  have hf := loss_pos a.pos
  have hδ : (N:ℝ)*(lossFactor D / side L^7) ≤ 2 * Cap.envelope D := by
    rw [rho,div_le_iff₀ (volume_pos _),vol] at hr
    have hl : 1 ≤ side L := by unfold side; linarith [Nat.cast_nonneg (α := ℝ) L]
    have hn' : (N:ℝ) ≤ 2*side L^7 :=
      hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) zero_le_two)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_right_comm 2]
    gcongr
  exact (hb.swap_total (law_sum _ _ _ _) s hk hk').trans
    ((cap_swap ht h5 hb.one hA (by positivity) hδ).trans
      (div_le_div_of_nonneg_left (by norm_num) a.pos hD))

theorem window_tags (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ {L N : ℕ} {g β D : ℝ}, Regime L N g β D →
    Real.exp (Real.exp (D^38)) ≤ N → rho L N ≤ 2 →
    ∀ e : Fin k ↪ Fin N, tv (deletedLaw (law L N g β) e) (equally k) ≤ c/D := by
  obtain ⟨c,hc,h⟩ := tagged_mix k
  refine ⟨c*70,by positivity,?_⟩
  intro L N g β D a hn hr e
  rw [mul_div_assoc]
  exact h (div_nonneg (by norm_num) a.pos.le) (law_sum _ _ _ _) (a.swap_window hn hr) e

def Growing (r : Run) (d : ℕ → ℝ) : Prop :=
  Tendsto d atTop atTop ∧ ∀ᶠ n in atTop,
    0 ≤ r.g n ∧ r.g n ≤ d n ∧ r.g n * r.N n / side (r.L n) ≤ d n ∧
    (r.N n:ℝ) / side (r.L n)^3 ≤ ((2:ℕ):ℝ) ∧ side (r.L n)^2 ≤ d n * r.β n ∧
    Real.exp (Real.exp (d n ^ 38)) ≤ r.N n

def Tagged (r : Run) : Prop := ∀ (k : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (r.N n), tv (deletedLaw (r.distribution n) e) (equally k) < ε

theorem Growing.tags {r : Run} {d : ℕ → ℝ} (a : Growing r d) : Tagged r := by
  intro k ε hε
  obtain ⟨c,hc,h⟩ := window_tags k
  filter_upwards [a.1.eventually (eventually_ge_atTop 4096),a.2,
    a.1.eventually (eventually_gt_atTop (c/ε))] with n hd ha hp
  obtain ⟨hg,hu,hv,hr,ht,hn⟩ := ha
  have b : Regime (r.L n) (r.N n) (r.g n) (r.β n) (d n) :=
    ⟨hd,hg,hu,(div_le_iff₀ (side_pos _)).mp hv,ht⟩
  intro e
  apply lt_of_le_of_lt (h b hn (by rw [rho,vol];exact hr) e)
  exact (div_lt_iff₀ b.pos).mpr (by rw [mul_comm];exact (div_lt_iff₀ hε).mp hp)

end Dilute
