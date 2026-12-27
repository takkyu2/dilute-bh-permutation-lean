module

public import Gas.Model
public import BH.PathTrace

/-!
# Symmetric projection and the trace on ordered names
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

theorem contact_eq (X : Config L N) : contact X = pairs (pack X) := by
  rw [contact, ← pairs_sum]
  ring

theorem H_eq (L N : ℕ) (g : ℝ) : H L N g = pathGen L N g := by
  unfold H pathGen externalRaw
  congr 1
  · congr 1
    funext X
    simp [contact_eq, onsite]
  ext X Y
  rw [of_apply, tier, Matrix.sum_apply]
  exact sum_congr rfl fun i _ => (slot_entry i (neighbors L) X Y).symm

theorem mass_eq (g β : ℝ) (π : Perm N) :
    mass L g β π = ∑ X, paths L N g β X (X ∘ π) := by
  rw [mass, H_eq]
  rfl

def order (N : ℕ) : ℝ := Fintype.card (Perm N)

theorem order_pos (N : ℕ) : 0 < order N := by unfold order; positivity

theorem order_eq (N : ℕ) : order N = Nat.factorial N := by
  simp [order, Perm, Fintype.card_perm]

def rename (σ : Perm N) : Equiv.Perm (Config L N) :=
  Equiv.arrowCongr σ.symm (Equiv.refl _)

theorem rename_apply (σ : Perm N) (X : Config L N) :
    rename σ X = X ∘ σ := rfl

theorem project_sum (f : Config L N → ℝ) (X : Config L N) :
    (∑ σ : Perm N, f (X ∘ σ)) = order N * (B L N *ᵥ (B L N)ᵀ *ᵥ f) X := by
  let r : Config L N → ℝ := fun Y => ∑ σ : Perm N, f (Y ∘ σ)
  have hu : ∀ σ : Perm N, ∀ Y, r (Y ∘ σ) = r Y := by
    intro σ Y
    exact (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Perm N => f (Y ∘ τ)))
  have he : (B L N)ᵀ *ᵥ r = order N • ((B L N)ᵀ *ᵥ f) := by
    funext m
    simp only [mulVec,dotProduct,r,mul_sum,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    have ht (σ : Perm N) : (∑ Y, (B L N)ᵀ m Y * f (Y ∘ σ)) =
        ∑ Y, (B L N)ᵀ m Y * f Y := by
      refine Fintype.sum_equiv (rename σ) _ _ fun Y => ?_
      simp only [rename_apply, B, transpose_apply, of_apply, pack_perm]
    simp only [ht,sum_const,card_univ,nsmul_eq_mul,order,mul_sum]
  have h := congrFun (projection_fixes hu) X
  rw [he,mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm

theorem sum_named (A : Raw L N) :
    (∑ π : Perm N, ∑ X, A X (X ∘ π)) = order N * (stamped A).trace := by
  rw [sum_comm]
  have h (X : Config L N) :
      (∑ π : Perm N, A X (X ∘ π)) = order N * (A * B L N * (B L N)ᵀ) X X := by
    rw [project_sum (A X) X, mulVec_mulVec, ← transpose_transpose (B L N * (B L N)ᵀ),
        transpose_mul, transpose_transpose, Matrix.mul_assoc A]
    simp only [mulVec,dotProduct,Matrix.mul_apply,transpose_apply,mul_comm]
  simp_rw [h]
  rw [← mul_sum]
  congr 1
  change (A * B L N * (B L N)ᵀ).trace = _
  rw [trace_mul_cycle, stamped]

theorem norm_eq (L N : ℕ) (g β : ℝ) : totalMass L N g β = order N * sectorZ L N g β := by
  simp only [totalMass, mass_eq]
  rw [sum_named, (paths_acts L N g β).stamp]
  rfl

theorem norm_pos (L N : ℕ) (g β : ℝ) : 0 < totalMass L N g β := by
  rw [norm_eq]
  exact mul_pos (order_pos N) (total_pos (ext_symm _ _ _) β)

theorem law_nn {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β) (π : Perm N) :
    0 ≤ law L N g β π := by
  rw [law, mass_eq]
  exact div_nonneg (sum_nonneg fun _ _ => (paths_sub hg hb).pos _ _) (norm_pos _ _ _ _).le

theorem law_sum (L N : ℕ) (g β : ℝ) : ∑ π, law L N g β π = 1 := by
  simp only [law, ← sum_div]
  exact div_self (norm_pos L N g β).ne'

theorem micro_relabel (g t : ℝ) (σ : Perm N) (X Y : Config L N) :
    micro L N g t (X ∘ σ) (Y ∘ σ) = micro L N g t X Y := by
  simp only [micro, of_apply, pack_perm, liftAll, tens, Function.comp_apply]
  exact congrArg (_ * ·) (Equiv.prod_comp σ (fun i => walk L t (X i) (Y i)))

theorem pow_relabel {A : Raw L N} (σ : Perm N)
    (ha : ∀ X Y, A (X ∘ σ) (Y ∘ σ) = A X Y) (n : ℕ) (X Y : Config L N) :
    (A ^ n) (X ∘ σ) (Y ∘ σ) = (A ^ n) X Y := by
  induction n generalizing X Y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Matrix.one_apply]
    simp only [show X ∘ σ = Y ∘ σ ↔ X = Y from (rename σ).injective.eq_iff]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    exact (Fintype.sum_equiv (rename σ) _ _ fun Z =>
      congrArg₂ (· * ·) (ih X Z).symm (ha Z Y).symm).symm

theorem paths_relabel {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) (σ : Perm N)
    (X Y : Config L N) : paths L N g β (X ∘ σ) (Y ∘ σ) = paths L N g β X Y := by
  apply tendsto_nhds_unique (mesh_limit hg hb _ _)
  exact (mesh_limit hg hb X Y).congr fun n =>
    (pow_relabel σ (micro_relabel g (β/n) σ) n X Y).symm

theorem mass_conj {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) (σ π : Perm N) :
    mass L g β (σ * π * σ⁻¹) = mass L g β π := by
  rw [mass_eq, mass_eq]
  refine Fintype.sum_equiv (rename σ) _ _ fun X => ?_
  have hd : (X ∘ (σ * π * σ⁻¹)) ∘ σ = (X ∘ σ) ∘ π := by
    funext i
    simp
  rw [← paths_relabel hg hb σ, hd, rename_apply]

end Dilute
