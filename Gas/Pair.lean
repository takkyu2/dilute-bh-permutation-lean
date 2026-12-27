module

public import Gas.Limit

/-!
# Same-cycle lower bound at and beyond diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β : ℝ} {i j : Fin N}

theorem spend (L N : ℕ) (hg : 0 ≤ g) :
    4.04 * g * budget L N g ≤ N * (swapCost L N g - 0.02 - 2.02*g) := by
  have hs := side_pos L
  have hn : 0 ≤ A L N g := by unfold A; positivity
  have he : 4.04 * g * budget L N g =
      N * (4.04*g + 3.03*A L N g * (A L N g + 1.006)) := by
    unfold budget A;ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  change _ ≤ 0.02 + 3 * (2.1*g + 1.5*A L N g*(1 + A L N g)) - 0.02 - 2.02*g
  nlinarith [sq_nonneg (A L N g)]

/-- A fixed pair in the named trace, with coincident positions allowed.
No assumptions about the other cycles or about typical environments are used. -/
theorem pair_lower (hL : 16 ≤ side L) (hg : 0 ≤ g) (hβ : side L^2 ≤ β)
    (ne : i ≠ j) :
    1/2 * Real.exp (-swapCost L N g) ≤ pairProb L g β i j := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by
    have := i.isLt;omega)
  have hh := continuous_join hL hg hβ ne (swapCost L N g)
  have hc : 1 ≤ Real.exp (swapCost L N g) * (2 * pairProb L g β i j) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hh,spend L N hg]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hc]

end Dilute
