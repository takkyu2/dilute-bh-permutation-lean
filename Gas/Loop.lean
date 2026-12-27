module

public import Gas.Equilibrium

/-!
# Closing the permutation trace and moving the time cut
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

def twisted (A : Raw L N) (π : Perm N) : ℝ := ∑ X, A X (X ∘ π)
def circle (A : Raw L N) := ∑ π, twisted A π
def uniformLabels (A : Raw L N) : Prop := ∀ (σ : Perm N) (X Y : Config L N),
  A (X ∘ σ) (Y ∘ σ) = A X Y

theorem circle_eq (A : Raw L N) : circle A = order N * closure A := sum_named A

theorem uniformLabels.iterate {A : Raw L N} (ha : uniformLabels A) (k : ℕ) :
    uniformLabels (A ^ k) := fun σ => pow_relabel σ (ha σ) k

theorem uniformLabels.rotate {A : Raw L N} (ha : uniformLabels A) (D : Raw L N) :
    circle (A * D) = circle (D * A) := by
  apply sum_congr rfl
  intro π _
  simp only [twisted,Matrix.mul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  refine Fintype.sum_equiv (rename π) _ _ fun X => ?_
  rw [rename_apply,ha,mul_comm]

theorem uniformLabels.time {A : Raw L N} (ha : uniformLabels A) (i j k : ℕ)
    (F : Config L N → ℝ) :
    circle (A^i * diagonal F * A^j * A^k) =
      circle (diagonal F * A^(i+j+k)) := by
  simp only [Matrix.mul_assoc]
  rw [(ha.iterate i).rotate]
  simp only [Matrix.mul_assoc, ← pow_add,show j+k+i = i+j+k by omega]

theorem uniformLabels.conjugate {A : Raw L N} (ha : uniformLabels A) (σ π : Perm N) :
    twisted A (σ * π * σ⁻¹) = twisted A π := by
  refine Fintype.sum_equiv (rename σ) _ _ fun X => ?_
  have hd : (X ∘ (σ * π * σ⁻¹)) ∘ σ = (X ∘ σ) ∘ π := by
    funext i
    simp
  rw [← ha σ,hd,rename_apply]

theorem circle_nn {A : Raw L N} (ha : ∀ X Y, 0 ≤ A X Y) : 0 ≤ circle A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ha _ _

theorem circle_diagonal (A : Raw L N) (F : Config L N → ℝ) :
    circle (diagonal F * A) = ∑ π : Perm N, ∑ X, F X * A X (X ∘ π) := by
  simp only [circle,twisted,diagonal_mul]

end Dilute
