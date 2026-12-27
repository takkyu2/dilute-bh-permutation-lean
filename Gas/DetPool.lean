module

public import Gas.DetLoss

/-!
# Averaging outgoing rows within each vertex
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

variable (c : α → V) (D : Finset α)

def pool (v : V) := D.filter (fun i => c i = v)

omit [Fintype α] [DecidableEq α] [Fintype V] in
theorem in_pool {v : V} : i ∈ pool c D v ↔ i ∈ D ∧ c i = v := mem_filter

def averageRow (π : Equiv.Perm α) (v : V) :=
  ((pool c D v).card:ℝ)⁻¹ • ∑ j ∈ pool c D v, shift π j

def meanCoeff (π : Equiv.Perm α) (T : Finset α) :=
  (pick T (averageRow c D π ∘ c) eye).det

def Symmetry (w : Equiv.Perm α → ℝ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, c i = c j → ∀ π, w (π * Equiv.swap i j) = w π

omit [Fintype α] [Fintype V] in
theorem average_swap {D : Finset α} (hi : i ∈ D) (hj : j ∈ D) (he : c i = c j)
    (π : Equiv.Perm α) (v : V) :
    averageRow c D (π * Equiv.swap i j) v = averageRow c D π v := by
  have hs (k : α) : k ∈ pool c D v → Equiv.swap i j k ∈ pool c D v := by
    simp only [in_pool,Equiv.swap_apply_def]
    split_ifs <;> grind
  unfold averageRow
  congr 1
  exact sum_bij' (fun k _ => Equiv.swap i j k) (fun k _ => Equiv.swap i j k)
    hs hs (by simp) (by simp) (fun _ _ => rfl)

theorem coeff_swap (π : Equiv.Perm α) (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) :
    coeff (π * Equiv.swap i j) T = -coeff π T := by
  have he : pick T (shift (π * Equiv.swap i j)) eye =
      (pick T (shift π) eye).submatrix (Equiv.swap i j) id := by
    ext k l
    by_cases h : k = i
    · simp [h,pick_apply,hi,hj,shift]
    by_cases h' : k = j
    · simp [h',pick_apply,hi,hj,shift]
    simp [pick_apply,shift,Equiv.swap_apply_of_ne_of_ne h h']
  rw [coeff,he,det_permute,Equiv.Perm.sign_swap ne]
  simp [coeff]

omit [Fintype V] in
theorem repeated (π : Equiv.Perm α) (h : ¬Set.InjOn c T) : meanCoeff c D π T = 0 := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,he,ne⟩ := h
  apply det_zero_of_row_eq ne
  change i ∈ T at hi
  change j ∈ T at hj
  simp [pick_apply,hi,hj,he]

theorem det_linear (A : Matrix α α ℝ) (i : α) (B : Finset α) (f : α → α → ℝ) :
    (A.updateRow i (∑ j ∈ B, f j)).det = ∑ j ∈ B, (A.updateRow i (f j)).det := by
  induction B using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,zero_smul,zero_mul] using A.det_updateRow_smul i 0 (0:α → ℝ)
  | @insert j B hj ih => rw [sum_insert hj,sum_insert hj,det_updateRow_add,ih]

def partialRows (T U : Finset α) (π : Equiv.Perm α) :=
  pick T (fun i => if i ∈ U then averageRow c D π (c i) else shift π i) eye

omit [Fintype α] [Fintype V] in
theorem partial_swap {D U : Finset α} (ht : T ⊆ D) (hin : Set.InjOn c T)
    (hi : i ∈ T) (hu : i ∉ U) (hj : j ∈ pool c D (c i)) (π : Equiv.Perm α) :
    partialRows c D T U (π * Equiv.swap i j) =
      (partialRows c D T U π).updateRow i (shift π j) := by
  obtain ⟨hj,he⟩ := (in_pool c D).mp hj
  ext k l
  by_cases h : k = i
  · simp [h,partialRows,pick_apply,hi,hu,shift]
  rw [updateRow_ne h]
  by_cases hk : k ∈ T
  · have hn : k ≠ j := fun e => h (hin hk hi (e ▸ he))
    simp [partialRows,pick_apply,hk,average_swap c (ht hi) hj he.symm,shift,
      Equiv.swap_apply_of_ne_of_ne h hn]
  simp [partialRows,pick_apply,hk]

end Dilute.Route
