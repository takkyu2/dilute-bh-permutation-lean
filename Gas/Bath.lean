module

public import Gas.Box

/-!
# Symmetrization in the bath variables
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


def sym (L N : ℕ) : Raw L N := B L N * (B L N)ᵀ

theorem sym_tr (L N : ℕ) : (sym L N)ᵀ = sym L N := by rw [sym,transpose_mul,transpose_transpose]

theorem sym_mul (L N : ℕ) : sym L N * sym L N = sym L N := by
  rw [sym,← Matrix.mul_assoc,Matrix.mul_assoc (B L N),B_isometry,Matrix.mul_one]

theorem sym_nn (X Y : Config L N) : 0 ≤ sym L N X Y := by
  rw [sym,Matrix.mul_apply]
  exact sum_nonneg fun _ _ => by simp only [B,transpose_apply,of_apply];split_ifs <;> positivity

theorem sym_paths (L N : ℕ) (g β : ℝ) :
    (paths L N g β * sym L N).trace = sectorZ L N g β := by
  rw [sym,← Matrix.mul_assoc,trace_mul_cycle,← stamped,(paths_acts L N g β).stamp]
  rfl

theorem sym_fix (f : Config L N → ℝ) (σ : Perm N) (X : Config L N) :
    (sym L N *ᵥ f) (X ∘ σ) = (sym L N *ᵥ f) X := by
  rw [sym,← mulVec_mulVec,B_mulVec,B_mulVec,pack_perm]

variable {k : ℕ} (e : Slots N k)

def joined (σ : Perm k) (τ : Perm (N-k)) : Perm N :=
  (e.symm.trans (Equiv.sumCongr σ τ)).trans e

theorem joined_asm (σ : Perm k) (τ : Perm (N-k)) (X : Config L k) (Y : Config L (N-k)) :
    assemble L e (X,Y) ∘ joined e σ τ = assemble L e (X ∘ σ,Y ∘ τ) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [Function.comp_apply,show joined e σ τ (e i) = e (Equiv.sumCongr σ τ i) by simp [joined],
    assemble_apply,assemble_apply]
  cases i <;> rfl

def bath (L : ℕ) (e : Slots N k) := box e (1 : Raw L k) (sym L (N-k))

theorem bath_tr (L : ℕ) : (bath L e)ᵀ = bath L e := by
  rw [bath,box_transpose,transpose_one,sym_tr]

theorem bath_mul (L : ℕ) : bath L e * bath L e = bath L e := by
  rw [bath,box_mul,Matrix.one_mul,sym_mul]

theorem bath_nn (X Y : Config L N) : 0 ≤ bath L e X Y := by
  rw [bath,box_apply,Matrix.one_apply]
  exact mul_nonneg (by split <;> norm_num) (sym_nn _ _)

theorem bath_sum (f : Config L N → ℝ) (X : Config L N) :
    (∑ τ : Perm (N-k), f (X ∘ joined e 1 τ)) = order (N-k) * (bath L e *ᵥ f) X := by
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  simp only [joined_asm,bath,box_right,sym,← mulVec_mulVec]
  exact project_sum (fun Y => f (assemble L e (U,Y))) V

end Dilute
