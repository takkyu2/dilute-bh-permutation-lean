module

public import Gas.Growing

/-!
# Diffusive and strictly subdiffusive examples of convergence of tagged laws
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem Diffusive.tags {r : Run} (a : Diffusive r) : Tagged r := by
  obtain ⟨D,b⟩ := a.parameters
  intro k ε hε
  obtain ⟨c,hc,h⟩ := window_tags k
  let R := max D (c/ε + 1)
  have he : c/ε < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  filter_upwards [(b.larger (le_max_left D (c/ε+1))).scale,b.population,
    b.n_limit.eventually (eventually_ge_atTop (Real.exp (Real.exp (R^38))))] with n ha hr hn
  intro e
  apply lt_of_le_of_lt (h ha hn hr e)
  exact (div_lt_iff₀ ha.pos).mpr (by rw [mul_comm];exact (div_lt_iff₀ hε).mp he)

def fastBox (n : ℕ) : ℕ := ⌈Real.exp (Real.exp ((n:ℝ)^38))⌉₊
def fastRun : Run := ⟨fastBox,fun n => n*(fastBox n+3),fun _ => 1,fun n => side (fastBox n)^2/n⟩

theorem fast_data (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (Real.exp ((n:ℝ)^38)) ≤ (fastRun.N n:ℝ) ∧
    (fastRun.N n:ℝ) = n * side (fastRun.L n) ∧ (n:ℝ) ≤ side (fastRun.L n) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (fastRun.N n:ℝ) = n * side (fastRun.L n) := by simp [fastRun,side]
  have ht : Real.exp (Real.exp ((n:ℝ)^38)) ≤ side (fastRun.L n) :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))
  refine ⟨ht.trans (h2.symm ▸ le_mul_of_one_le_left (side_pos _).le h1),h2,?_⟩
  have h3 := le_self_pow₀ h1 (by decide : 38 ≠ 0)
  linarith only [h3,ht,Real.add_one_le_exp ((n:ℝ)^38),Real.add_one_le_exp (Real.exp ((n:ℝ)^38))]

theorem fast_growing : Growing fastRun (fun n => n) ∧ Tendsto fastRun.ratio atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, fastRun.β n * (fastRun.N n:ℝ) / side (fastRun.L n)^3 = 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨⟨ht,?_⟩,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨he,hm,hl⟩ := fast_data n hn
    have hp := side_pos (fastRun.L n)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : 0 < (n:ℝ) := by linarith
    refine ⟨zero_le_one,h1,?_,?_,?_,he⟩
    · rw [hm,show fastRun.g n = 1 from rfl,one_mul, mul_div_cancel_right₀ _ hp.ne']
    · rw [Nat.cast_ofNat,hm,div_le_iff₀ (by positivity)]
      have h2 := le_self_pow₀ (h1.trans hl) (by decide : 2 ≠ 0)
      linarith only [mul_le_mul_of_nonneg_right (hl.trans h2) hp.le,pow_pos hp 3]
    change side (fastRun.L n)^2 ≤ (n:ℝ)*(side (fastRun.L n)^2/n)
    rw [mul_div_cancel₀ _ hn'.ne']
  · refine (ht.const_div_atTop 1).congr (fun n => ?_)
    change 1/(n:ℝ) = side (fastRun.L n)^2/n/side (fastRun.L n)^2
    rw [div_right_comm,div_self (pow_pos (side_pos _) 2).ne']
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(fast_data n hn).2.1]
  have hp := side_pos (fastRun.L n)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change (side (fastRun.L n)^2/n)*(n*side (fastRun.L n))/side (fastRun.L n)^3 = 1
  field_simp

end Dilute
