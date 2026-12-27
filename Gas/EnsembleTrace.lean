module

public import Gas.TagPositions

/-!
# Trace expectations as sums of real quadratic forms
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


section

variable {ι κ : Type} [Fintype ι] [Fintype κ] (V : Matrix ι κ ℝ)

theorem covar (A : SqR ι) :
    (V*Vᵀ*A).trace = ∑ j, V.col j ⬝ᵥ A *ᵥ V.col j := by
  rw [← trace_mul_cycle,Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,col,mulVec,dotProduct]

omit [Fintype ι] in
theorem covar_point (i : ι) :
    (V*Vᵀ) i i = ∑ j, V.col j i ^ 2 := by
  simp only [Matrix.mul_apply,col,transpose_apply,sq]

theorem covar_form (A : SqR ι) (Z : ℝ) :
    form V.col Z A = (V * Vᵀ * A).trace / Z := by rw [form,covar]

end

variable {k : ℕ} {g β : ℝ} (e : Slots N k)

def tagT (L : ℕ) (e : Slots N k) (g β : ℝ) := paths L N g β * bath L e

theorem tagT_tr (L : ℕ) (g β : ℝ) : (tagT L e g β)ᵀ = tagT L e g β := by
  rw [tagT,transpose_mul,paths_symm,bath_tr,bath_paths]

theorem tagT_bath (L : ℕ) (g β : ℝ) : bath L e * tagT L e g β = tagT L e g β := by
  rw [tagT,← Matrix.mul_assoc,← bath_paths,Matrix.mul_assoc,bath_mul]

theorem tagT_square (L : ℕ) (g β : ℝ) :
    tagT L e g (β/2) * (tagT L e g (β/2))ᵀ = tagT L e g β := by
  rw [tagT_tr,tagT,tagT,← Matrix.mul_assoc,Matrix.mul_assoc (paths _ _ _ _),
    ← bath_paths,← Matrix.mul_assoc,Matrix.mul_assoc _ (bath L e),bath_mul,
    paths,paths,← thermal_add (pathGen_symm _ _ _),add_halves]

theorem tag_ensemble (hg : 0 ≤ g) (hb : 0 ≤ β) (L : ℕ) :
    Ensemble (tagT L e g (β/2)).col (tagZ L e g β) (tagLaw e hg hb) where
  pos := tag_pos _ _ _ _
  point X := by
    rw [← covar_point,tagT_square]
    rfl

theorem tag_form (g β : ℝ) (A : Raw L N) :
    form (tagT L e g (β/2)).col (tagZ L e g β) A =
      (tagT L e g β * A).trace / tagZ L e g β := by rw [covar_form,tagT_square]

end Dilute
