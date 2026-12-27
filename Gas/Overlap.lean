module

public import Gas.Cut
public import Gas.Join

/-!
# From a path exchange to overlap of named weights
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

def overlap (A : Raw L N) (i j : Fin N) :=
  ∑ π, min (twisted A π) (twisted A (π * Equiv.swap i j))

theorem overlap_conj {A : Raw L N} (ha : uniformLabels A) (σ : Perm N) (i j : Fin N) :
    overlap A (σ i) (σ j) = overlap A i j := by
  let c := (Equiv.mulLeft σ).trans (Equiv.mulRight σ⁻¹)
  refine (Fintype.sum_equiv c _ _ fun π => ?_).symm
  have he : c π * Equiv.swap (σ i) (σ j) = σ * (π * Equiv.swap i j) * σ⁻¹ := by
    ext k
    simp only [c,Equiv.trans_apply,Equiv.coe_mulRight,Equiv.coe_mulLeft,Equiv.Perm.mul_apply]
    by_cases hi : k = σ i
    · subst k; simp
    by_cases hj : k = σ j
    · subst k; simp
    have h1 : σ⁻¹ k ≠ i := by simpa using (Equiv.Perm.inv_eq_iff_eq.mp.mt hi)
    have h2 : σ⁻¹ k ≠ j := by simpa using (Equiv.Perm.inv_eq_iff_eq.mp.mt hj)
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [he,ha.conjugate,show c π = σ * π * σ⁻¹ from rfl,ha.conjugate]

theorem move_tip (A : Raw L N) {D : Raw L N} (hd : uniformLabels D) (σ π : Perm N) :
    (∑ X, ∑ Y, A X (Y ∘ σ) * D Y (X ∘ π)) = twisted (A*D) (π*σ) := by
  refine sum_congr rfl fun X _ => ?_
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (rename σ) _ _ fun Y => ?_
  rw [rename_apply,← hd σ Y (X ∘ π)]
  rfl

theorem close_swap (A B : Raw L N) {D : Raw L N} (hd : uniformLabels D)
    (hn : ∀ X Y, 0 ≤ D X Y) (i j : Fin N) {c r : ℝ}
    (he : ∀ X Y, c * A X Y ≤
      Real.exp r * min (A X Y) (A X (Y ∘ Equiv.swap i j)) + B X Y) :
    c * circle (A*D) ≤ Real.exp r * overlap (A*D) i j + circle (B*D) := by
  rw [circle,overlap,circle,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun π _ => ?_
  let σ := Equiv.swap i j
  let f (X Y : Config L N) := min (A X Y) (A X (Y ∘ σ)) * D Y (X ∘ π)
  have h : (∑ X, ∑ Y, f X Y) ≤ min (twisted (A*D) π) (twisted (A*D) (π*σ)) := by
    apply le_min
    · simp only [twisted,Matrix.mul_apply]
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hn _ _)
    rw [← move_tip _ hd]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hn _ _)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) _)
  simp only [twisted,Matrix.mul_apply,mul_sum,← sum_add_distrib,f,← mul_assoc,← add_mul]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (he _ _) (hn _ _)

end Dilute
