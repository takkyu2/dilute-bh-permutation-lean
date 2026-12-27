module

public import Gas.Regime
public import Gas.Whole

/-!
# Cost of the insertion for all particle numbers
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β D : ℝ}

theorem Regime.insert_cost (a : Regime L N g β D) (hn : 0 < N) :
    sweep (L+3) (oneCost N g β (0 : Landscape L)) ≤
      D^6 / side L^2 * ((N+1 : ℝ) * volume L^2) := by
  refine (whole_cost hn a.repulsive a.warm.le).trans ?_
  have hs := side_pos L
  have hd := a.pos
  have hp := le_trans (le_add_of_nonneg_left
    (meanK_nonneg N g β (0 : Landscape L))) (a.energy hn)
  rw [le_div_iff₀ (by positivity)] at hp
  have he : g*N ≤ D*side L := a.strength
  have hv : D ≤ D^5 := le_self_pow₀ a.d1 (by norm_num)
  rw [vol]
  field_simp
  have h : g ≤ D * side L := a.coupling.trans (le_mul_of_one_le_right hd.le
    (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) L]))
  have hd' : 4 * D^5 ≤ D^6 := by
    rw [show (6:ℕ) = 5+1 by rfl,pow_succ D 5,mul_comm (D^5) D]
    exact mul_le_mul_of_nonneg_right (by linarith [a.big]) (by positivity)
  unfold side at *
  linarith only [mul_le_mul_of_nonneg_right hp hs.le,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ (L+3:ℝ)*N by positivity),
    mul_le_mul_of_nonneg_right hd' (show 0 ≤ (L+3:ℝ)*N by positivity),
    show 0 ≤ (L+3:ℝ)*D^6 by positivity,show 0 ≤ (L+3:ℝ)*N*D^5 by positivity]

end Dilute
