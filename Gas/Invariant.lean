module

public import Gas.Bath

/-!
# Invariance of the partial symmetry sector under the microscopic dynamics
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


theorem jump_perm (σ : Perm N) (X : Config L N) (i : Fin N) (d : Dir) :
    jump X (σ i) d ∘ σ = jump (X ∘ σ) i d := by
  funext j
  by_cases h : j = i <;> simp [h,jump,Function.comp_apply]

theorem gen_perm (g : ℝ) (σ : Perm N) (f : Config L N → ℝ) (X : Config L N) :
    (pathGen L N g *ᵥ f) (X ∘ σ) = (pathGen L N g *ᵥ fun Y => f (Y ∘ σ)) X := by
  simp only [pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,pack_perm,tier_dir]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun i => by simp only [jump_perm]

variable {k : ℕ} (e : Slots N k)

theorem bath_B (L : ℕ) : bath L e * B L N = B L N := by
  ext X m
  apply mul_left_cancel₀ (order_pos (N-k)).ne'
  change order (N-k) * (bath L e *ᵥ (B L N).col m) X = _
  rw [← bath_sum]
  simp only [B,col,transpose_apply,of_apply,pack_perm,sum_const,card_univ,nsmul_eq_mul,order]

theorem B_bath (L : ℕ) : (B L N)ᵀ * bath L e = (B L N)ᵀ := by
  simpa only [transpose_mul,bath_tr] using congrArg Matrix.transpose (bath_B e L)

theorem bath_gen (L : ℕ) (g : ℝ) :
    pathGen L N g * bath L e = bath L e * pathGen L N g := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let f : Config L N → ℝ := Pi.single i 1
  rw [← mulVec_mulVec,← mulVec_mulVec]
  funext X
  apply mul_left_cancel₀ (order_pos (N-k)).ne'
  change order (N-k) * (pathGen L N g *ᵥ bath L e *ᵥ f) X =
    order (N-k) * (bath L e *ᵥ pathGen L N g *ᵥ f) X
  rw [← bath_sum]
  simp only [gen_perm]
  change order (N-k) * (∑ Y, pathGen L N g X Y * (bath L e *ᵥ f) Y) =
    ∑ τ : Perm (N-k), ∑ Y, pathGen L N g X Y * f (Y ∘ joined e 1 τ)
  rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Perm (N-k))))]
  apply sum_congr rfl
  intro Y _
  rw [← mul_sum,mul_left_comm]
  exact congrArg (pathGen L N g X Y * ·) (bath_sum e f Y).symm

theorem bath_paths (L : ℕ) (g β : ℝ) :
    paths L N g β * bath L e = bath L e * paths L N g β :=
  evolution_intertwine (pathGen_symm _ _ _) (pathGen_symm _ _ _) _ (bath_gen e L g) β

def tagZ (L : ℕ) (e : Slots N k) (g β : ℝ) := (paths L N g β * bath L e).trace

theorem inner_lower (L : ℕ) (g β : ℝ) : sectorZ L N g β ≤ tagZ L e g β := by
  have h := thermal_short (pathGen_symm L N g) β
    (short_transpose (short_iso (B_isometry L N))) (bath L e)
  rw [B_bath,transpose_transpose,bath_tr,bath_mul] at h
  rw [← sym_paths]
  exact h

theorem tag_pos (L : ℕ) (g β : ℝ) : 0 < tagZ L e g β :=
  (sector_pos _ _ _ _).trans_le (inner_lower _ _ _ _)

end Dilute
