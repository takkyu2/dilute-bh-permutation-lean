module

public import Gas.Labels
public import Gas.Depletion

/-!
# Tensor products in an arbitrary splitting of the named slots
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} (e : Slots N k)

def box (A : Raw L k) (B : Raw L (N-k)) : Raw L N :=
  Matrix.of fun X Y => A (tags e X) (tags e Y) * B (rest e X) (rest e Y)

theorem box_apply (A : Raw L k) (B : Raw L (N-k)) (X Y : Config L N) :
    box e A B X Y = A (tags e X) (tags e Y) * B (rest e X) (rest e Y) := rfl

theorem box_transpose (A : Raw L k) (B : Raw L (N-k)) :
    (box e A B)ᵀ = box e Aᵀ Bᵀ := rfl

theorem box_mul (A C : Raw L k) (B D : Raw L (N-k)) :
    box e A B * box e C D = box e (A*C) (B*D) := by
  ext X Y
  simp only [box_apply,Matrix.mul_apply]
  rw [← sum_split e (fun U => A (tags e X) U * C U (tags e Y))
    (fun V => B (rest e X) V * D V (rest e Y))]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem box_trace (A : Raw L k) (B : Raw L (N-k)) :
    (box e A B).trace = A.trace * B.trace :=
  sum_split e (fun X => A X X) (fun Y => B Y Y)

theorem both_eq (X Y : Config L N) : tags e X = tags e Y ∧ rest e X = rest e Y ↔ X=Y := by
  constructor
  · rintro ⟨h,t⟩
    exact (asm_both e X).symm.trans (by rw [h,t,asm_both])
  simp +contextual

theorem box_diag (u : Config L k → ℝ) (v : Config L (N-k) → ℝ) :
    box e (diagonal u) (diagonal v) = diagonal (fun X => u (tags e X) * v (rest e X)) := by
  ext X Y
  simp only [box_apply,diagonal_apply,ite_mul,zero_mul,mul_ite,mul_zero,← ite_and]
  have h : rest e X = rest e Y ∧ tags e X = tags e Y ↔ X = Y := and_comm.trans (both_eq e X Y)
  simp only [h]

theorem box_one : box e (1 : Raw L k) 1 = 1 := by
  simpa only [diagonal_one,mul_one] using box_diag e (fun _ : Config L k => 1) (fun _ => 1)

theorem box_smul (a : ℝ) (A : Raw L k) (B : Raw L (N-k)) :
    box e (a • A) B = a • box e A B := by
  ext X Y
  simp [box_apply,mul_assoc]

theorem box_action (A : Raw L k) (B : Raw L (N-k)) (v : Config L N → ℝ)
    (X : Config L k) (Y : Config L (N-k)) :
    (box e A B *ᵥ v) (assemble L e (X,Y)) =
    ∑ U, ∑ V, (A X U * B Y V) * v (assemble L e (U,V)) := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (assemble L e),Fintype.sum_prod_type]
  simp only [box_apply,tags_asm,rest_asm]


theorem box_right (B : Raw L (N-k)) (v : Config L N → ℝ)
    (X : Config L k) (Y : Config L (N-k)) :
    (box e 1 B *ᵥ v) (assemble L e (X,Y)) =
      (B *ᵥ fun V => v (assemble L e (X,V))) Y := by
  rw [box_action,sum_comm]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem box_left (A : Raw L k) (v : Config L N → ℝ)
    (X : Config L k) (Y : Config L (N-k)) :
    (box e A 1 *ᵥ v) (assemble L e (X,Y)) =
      (A *ᵥ fun U => v (assemble L e (U,Y))) X := by
  rw [box_action]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

include e in
theorem slot_sizes : (N-k)+k = N := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

end Dilute
