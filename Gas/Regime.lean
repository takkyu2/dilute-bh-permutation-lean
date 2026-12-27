module

public import Gas.Equilibrium

/-!
# A single bound for the coupling, strength and inverse diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g D β : ℝ}

structure Regime (L N : ℕ) (g β D : ℝ) : Prop where
  big : 4096 ≤ D
  repulsive : 0 ≤ g
  coupling : g ≤ D
  strength : g * N ≤ D * side L
  time : side L ^ 2 ≤ D * β

namespace Regime

variable (a : Regime L N g β D)

include a

theorem d1 : 1 ≤ D := by linarith [a.big]

theorem pos : 0 < D := zero_lt_one.trans_le a.d1

theorem warm : 0 < β := pos_of_mul_pos_right
  ((sq_pos_of_pos (side_pos L)).trans_le a.time) a.pos.le

theorem fewer {k : ℕ} (hk : k ≤ N) : Regime L k g β D :=
  ⟨a.big,a.repulsive,a.coupling,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
    a.repulsive).trans a.strength,a.time⟩

theorem density : g * rho L N ≤ D / side L ^ 2 := by
  have hs := side_pos L
  rw [rho,vol]
  field_simp
  exact a.strength.trans_eq (mul_comm _ _)

theorem energy (hN : 0 < N) :
    meanK N g β (0 : Landscape L) + g * testAvg g β 0 (@pairs L N) ≤
      D^5 * N / side L ^ 2 := by
  have hs := side_pos L
  have hd := a.pos
  have h := a.warm
  let u := side L / (8*D)
  have hu : 0 < u := by unfold u; positivity
  have he : u^2 ≤ β/8 := by
    unfold u
    field_simp
    nlinarith [a.time, mul_nonneg (sub_nonneg.mpr a.d1) (mul_pos hd h).le]
  have hk := ext_energy N g h hu he (0 : Landscape L)
  have hu' := ext_trial N g h (0 : Landscape L)
  simp only [Pi.zero_apply,sum_const_zero,mul_zero,add_zero] at hu'
  rw [show @countW L N 0 = (fun _ => 0) from funext count_zero] at hk
  simp only [show testAvg g β (0 : Landscape L) (fun _ : Fock L N => (0:ℝ)) = 0 by
    simp [testAvg],add_zero] at hk
  have ht : trial L N g ≤ D * N / side L^2 := by
    refine (trial_le L N a.repulsive).trans ?_
    have hm := mul_le_mul_of_nonneg_right a.density (Nat.cast_nonneg (α := ℝ) N)
    rw [div_mul_eq_mul_div] at hm
    linarith only [hm,show 0 ≤ D*N / side L^2 by positivity]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : 7/2 * volume L / u^3 / β ≤ 1792 * D^4 * N / side L^2 := by
    rw [vol];unfold u
    field_simp
    linarith only [a.time,le_mul_of_one_le_right (mul_pos hd h).le hn]
  have hq := mul_nonneg a.repulsive (testAvg_nonneg N g h.le (0 : Landscape L) pairs pairs_nonneg)
  have hd4 : D ≤ D^4 := le_self_pow₀ a.d1 (by norm_num)
  have hh : (8/7) * (D * N / side L^2 + 1792 * D^4 * N / side L^2) ≤ D^5 * N / side L^2 := by
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [pow_nonneg hd.le 4,hd4, mul_le_mul_of_nonneg_right a.big (pow_nonneg hd.le 4)]
  exact le_trans (by linarith only [hk,hu',ht,hc,hq]) hh

end Regime

end Dilute
