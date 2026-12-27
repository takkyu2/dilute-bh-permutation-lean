module

public import Gas.Labels
public import Gas.Energy

/-!
# Forgetting labelled coordinates in the constant mode
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (L : ℕ) (e : Slots N k)

theorem card_config (k : ℕ) :
    (Fintype.card (Config L k) : ℝ) = volume L^k := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

def forget : Matrix (Config L (N-k)) (Config L N) ℝ :=
  Matrix.of fun Y X => if rest e X = Y then (Real.sqrt (volume L ^ k))⁻¹ else 0

theorem forget_iso : forget L e * (forget L e)ᵀ = 1 := by
  ext X Y
  rw [Matrix.mul_apply,← Equiv.sum_comp (assemble L e),Fintype.sum_prod_type]
  simp only [forget,transpose_apply,of_apply,rest_asm,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,card_config,Matrix.one_apply,mul_ite,mul_zero]
  have hv := volume_pos L
  rw [← sq,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  simp only [show Y = X ↔ X = Y from eq_comm]

theorem short_iso {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (h : Mᵀ * M = 1) : short M := by
  intro v
  simp only [sq]
  change (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ v
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,one_mulVec]

theorem short_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {M : Matrix ι κ ℝ} {U : Matrix κ μ ℝ} (h : short M) (k : short U) : short (M * U) :=
  fun v => by rw [← mulVec_mulVec];exact (h _).trans (k v)

def lowerTags : Matrix (Fock L (N-k)) (Fock L N) ℝ :=
  (B L (N-k))ᵀ * (forget L e * B L N)

theorem lowerTags_short : short (lowerTags L e) := by
  have ht : short (forget L e)ᵀ := short_iso (by rw [transpose_transpose,forget_iso])
  exact short_mul (short_transpose (short_iso (B_isometry L (N-k))))
    (short_mul (short_transpose ht) (short_iso (B_isometry _ _)))

theorem lowerTags_acts :
    B L (N-k) * lowerTags L e = forget L e * B L N := by
  let U := forget L e * B L N
  have hi (m : Fock L N) (σ : Perm (N-k)) (Y : Config L (N-k)) :
      U.col m (Y ∘ σ) = U.col m Y := by
    have h (X : Config L k) : pack (assemble L e (X,Y ∘ σ)) = pack (assemble L e (X,Y)) :=
      assemble_pack e e (X,Y) (Equiv.refl _) σ
    change U (Y ∘ σ) m = U Y m
    simp only [U,Matrix.mul_apply,← Equiv.sum_comp (assemble L e),Fintype.sum_prod_type,
      forget,of_apply,rest_asm,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact sum_congr rfl fun X _ => by simp only [B,of_apply,h X]
  ext Y m
  have hh := congrFun (projection_fixes (hi m)) Y
  exact hh

end Dilute
