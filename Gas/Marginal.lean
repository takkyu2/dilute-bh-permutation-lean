module

public import Gas.Midpoint
public import Gas.Heat

/-!
# Fixed-time position bounds for a list of any size
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} {g β D s b : ℝ}

theorem stamped_mono {A R : Raw L N} {c : ℝ} (h : ∀ X Y, A X Y ≤ c * R X Y)
    (U : Op L N) (hu : ∀ i j, 0 ≤ U i j) :
    (U * stamped A).trace ≤ c * (U * stamped R).trace := by
  have h1 (i j : Fock L N) : stamped A i j ≤ c * stamped R i j := by
    rw [stamped,stamped,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro X _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (B_nonneg _ _)
    rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro Y _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h Y X) (B_nonneg _ _)
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,mul_sum]
  -- Keep the compressed entries together in this last multiplication.
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h1 j i) (hu _ _)

theorem Regime.midpoint (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hs : 0 < s) (ht : 2*(s+s) ≤ β) (hb : ∀ x y, walk L s x y ≤ b)
    (e : Slots N k) (F : Config L k → ℝ) (hf : ∀ x, 0 ≤ F x) :
    diagTrace (paths L N g β) (F ∘ tags e) ≤ ((b^2 * volume L)^k * ∑ x, F x) *
      ((2 * Real.exp ((s+s) * (k*(D^38/side L^2)))) * sectorZ L N g β) := by
  rw [read_middle _ _ _ s]
  refine (stamped_mono (paths_midpoint e a.repulsive hs hb F hf) _
    (thermal_ext_nonneg g _ (by linarith))).trans ?_
  rw [stamped_forget]
  have := volume_pos L
  have := sum_nonneg (s := univ) (fun x _ => hf x)
  exact mul_le_mul_of_nonneg_left (a.compress hl (by positivity) ht (lowerTags_short L e))
    (by positivity)

def inflation (D : ℝ) : ℝ := ((6*D)^3)^2 * Real.exp (D^37/2)

theorem inflation_pos (hd : 0 < D) : 0 < inflation D := by unfold inflation;positivity

theorem Regime.marginal (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (e : Slots N k) (F : Config L k → ℝ) (hf : ∀ x, 0 ≤ F x) :
    diagTrace (paths L N g β) (F ∘ tags e) ≤
      2 * sectorZ L N g β * ((inflation D/volume L)^k * ∑ x, F x) := by
  have hs := side_pos L
  have hd := a.pos
  have hv := volume_pos L
  have hp : (window L D + window L D) * (k*(D^38/side L^2)) = k*(D^37/2) := by
    unfold window;field_simp;ring
  refine (a.midpoint hl (window_pos L hd) a.window_le
    (heat_ceiling a.d1 le_rfl) e F hf).trans_eq ?_
  have he : ((6*D)^3/volume L)^2 * volume L = ((6*D)^3)^2 /volume L := by field_simp
  rw [hp,Real.exp_nat_mul,inflation,he, mul_div_right_comm, mul_pow (_ / volume L)]
  ring

end Dilute
