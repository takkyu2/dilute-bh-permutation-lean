module

public import BH.Compression
public import Gas.Canonical

/-!
# Splitting off an arbitrary ordered list of labels
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (e : Slots N k)

def tags (e : Slots N k) (X : Config L N) : Config L k := X ∘ e ∘ Sum.inl
def rest (e : Slots N k) (X : Config L N) : Config L (N-k) := X ∘ e ∘ Sum.inr

theorem tags_asm (X : Config L k) (Y : Config L (N-k)) :
    tags e (assemble L e (X,Y)) = X := by
  funext i
  exact assemble_apply e _ (.inl i)

theorem rest_asm (X : Config L k) (Y : Config L (N-k)) :
    rest e (assemble L e (X,Y)) = Y := by
  funext i
  exact assemble_apply e _ (.inr i)

theorem asm_both (X : Config L N) : assemble L e (tags e X,rest e X) = X := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [assemble_apply]
  cases i <;> rfl

theorem sum_split (f : Config L k → ℝ) (h : Config L (N-k) → ℝ) :
    (∑ X, f (tags e X) * h (rest e X)) = (∑ U, f U) * (∑ V, h V) := by
  rw [← Equiv.sum_comp (assemble L e),Fintype.sum_prod_type,sum_mul]
  simp only [tags_asm,rest_asm,mul_sum]

theorem sum_slots (f : Fin N → ℝ) :
    (∑ i, f i) = (∑ i, f (e (.inl i))) + ∑ i, f (e (.inr i)) := by
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]

theorem prod_slots (f : Fin N → ℝ) :
    (∏ i, f i) = (∏ i, f (e (.inl i))) * ∏ i, f (e (.inr i)) := by
  rw [← Equiv.prod_comp e f,Fintype.prod_sum_type]

theorem rest_pairs (X : Config L N) : pairs (pack (rest e X)) ≤ pairs (pack X) := by
  simp only [← contact_eq,contact,rest,Function.comp_apply]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sum_slots e (fun i => ∑ j : Fin N, if i=j then (0:ℝ) else if X i=X j then 1 else 0)]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  apply sum_le_sum
  intro i _
  conv_rhs => rw [sum_slots e]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  simp

theorem lift_split (V : Orb L) (X Y : Config L N) :
    liftAll N V X Y = liftAll k V (tags e X) (tags e Y) *
      liftAll (N-k) V (rest e X) (rest e Y) :=
  prod_slots e fun i => V (X i) (Y i)

end Dilute
