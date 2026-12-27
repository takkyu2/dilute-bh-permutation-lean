module

public import BH.Line
public import Gas.Positions
public import Gas.Regime

/-!
# Bounds for arbitrary fixed positive fractions of box diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β D t : ℝ}

theorem diag_wise (ht : 0 < t) (x y : Site L) :
    walk L t x y ≤ (2 / Real.sqrt (1+t) + 2 / side L)^3 := by
  refine (walk_top t x y).trans ?_
  rw [walk_product ht.le,sub_self]
  have hv : periodic L t 0 ≤ 2 / Real.sqrt (1+t) + 2 / side L :=
    (period_sparse L ht).trans (add_le_add_left
      ((le_div_iff₀ (by positivity)).mpr (central_all ht 0)) _)
  simpa only [Pi.zero_apply,prod_const,card_univ,Axis,Fintype.card_fin] using
    (prod_le_prod₀ (s := univ) (f := fun _ : Axis => periodic L t 0)
      (fun _ _ => (periodic_pos ht _).le) (fun _ _ => hv))

theorem heat_ceiling (hd : 1 ≤ D) (ht : side L ^ 2 / (4*D) ≤ t) (x y : Site L) :
    walk L t x y ≤ (6*D)^3 / volume L := by
  have h := side_pos L
  have hp : 0 < D := by linarith
  have hv : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine (diag_wise hv x y).trans ?_
  rw [vol, ← div_pow]
  have hr : side L ≤ 2 * D * Real.sqrt (1+t) := by
    have he := (div_le_iff₀ (by positivity)).mp ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_pos hp hv).le]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith only [hr,mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (1+t))]

def window (L : ℕ) (D : ℝ) := side L^2 / (4*D)

theorem window_pos (L : ℕ) {D : ℝ} (hd : 0 < D) : 0 < window L D := by
  unfold window;have := side_pos L;positivity

theorem Regime.window_le (a : Regime L N g β D) :
    2*(window L D+window L D) ≤ β := by
  have hd := a.pos
  unfold window
  field_simp
  linarith only [show ((L:ℝ)+3)^2 ≤ D*β from a.time]

end Dilute
