module

public import Gas.Variational

/-!
# Mesoscopic radius and quantitative errors

The parameter M is independent of the volume. We let M diverge after the
thermodynamic limit. The two small quantities are of different orders.
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


def reach (D C : ℝ) := 4*C*(1+D)*D

structure Tuned (D C M : ℝ) : Prop where
  d1 : 1 ≤ D
  c2 : 2 ≤ C
  wide : 2*reach D C ≤ M

variable {g β D C M c : ℝ}

theorem Tuned.c0 (a : Tuned D C M) : 0 ≤ C := zero_le_two.trans a.c2
theorem Tuned.d0 (a : Tuned D C M) : 0 < D := zero_lt_one.trans_le a.d1

theorem Tuned.m4 (a : Tuned D C M) : 4*D ≤ M := by
  refine le_trans ?_ a.wide
  rw [reach,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ a.d0.le
  nlinarith only [a.c2,mul_nonneg a.c0 a.d0.le]

theorem Tuned.m1 (a : Tuned D C M) : 1 ≤ M := by linarith [a.d1,a.m4]
theorem Tuned.m0 (a : Tuned D C M) : 0 < M := zero_lt_one.trans_le a.m1

theorem Tuned.range (a : Tuned D C M) (L : ℕ) :
    0 < side L / M ∧ (side L / M)^2 ≤ side L^2 := by
  have hp := div_pos (side_pos L) a.m0
  exact ⟨hp,pow_le_pow_left₀ hp.le (div_le_self (side_pos _).le a.m1) _⟩

theorem Tuned.heat (a : Tuned D C M) (x : Site L) :
    walk L ((side L/M)^2) x x ≤ (6*M^2)^3 / volume L := by
  apply heat_ceiling (one_le_pow₀ a.m1)
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos a.m0) (by nlinarith)

theorem Regime.loss_cap (a : Regime L N g β D) (b : Tuned D C M) :
    loss L N g (side L/M) ≤ 2*D / M^2 := by
  rw [loss,vol]
  have := b.m0
  have := side_pos L
  field_simp
  linarith only [a.strength]

theorem Regime.small_loss (a : Regime L N g β D) (b : Tuned D C M) :
    loss L N g (side L/M) ≤ 1/2 := by
  exact (a.loss_cap b).trans ((div_le_iff₀ (sq_pos_of_pos b.m0)).mpr
    (by nlinarith only [b.m4,b.m1]))

theorem Regime.size_cap (a : Regime L N g β D) (b : Tuned D C M)
    (hc' : c ≤ C) :
    size L N g (side L/M) c ≤ reach D C / (M*side L) := by
  have := b.m0
  have := side_pos L
  have := a.repulsive
  rw [size,vol,reach]
  field_simp
  have hh := mul_le_mul (mul_le_mul hc' (add_le_add_right a.coupling 1) (by positivity) b.c0)
    a.strength (by positivity) (by have := b.c0;have := b.d0;positivity)
  linarith only [hh]

theorem Regime.small_size (a : Regime L N g β D) (b : Tuned D C M)
    (hc' : c ≤ C) :
    size L N g (side L/M) c ≤ 1/2 := by
  refine (a.size_cap b hc').trans ((div_le_iff₀ (mul_pos b.m0 (side_pos _))).mpr ?_)
  linarith only [b.wide,le_mul_of_one_le_right b.m0.le (show 1 ≤ side L by
    unfold side; linarith [Nat.cast_nonneg (α := ℝ) L])]

end Dilute
