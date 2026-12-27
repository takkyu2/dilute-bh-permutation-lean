module

public import Gas.SegmentDrop
public import Gas.SoftSlab
public import Gas.Cut

/-!
# Rank-one domination of marked path integrals
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] (e : Slots N k) (S : Segment L Ω)

theorem taken_entry (p : Landscape L) (Z : Raw L (N-k)) (X Y : Config L N) :
    ((takeTags e p)ᵀ * Z * takeTags e p) X Y =
      siteProd p (tags e X) * siteProd p (tags e Y) * Z (rest e X) (rest e Y) := by
  simp only [Matrix.mul_apply,takeTags,of_apply,transpose_apply,ite_mul,zero_mul,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

theorem marked_cut (U : Raw L N) (hu : ∀ X Y, 0 ≤ U X Y) {p : Landscape L}
    {c : ℝ} {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ x y, S.single f x y ≤ c * p x * p y) :
    cut S U (fun w => ∏ i, f (markedPart e w i)) ≤
      c^k * circle ((takeTags e p)ᵀ * S.matrix (N-k) * takeTags e p * U) := by
  have he (X Y : Config L N) :
      S.measure N (fun w => ∏ i, f (markedPart e w i)) X Y ≤
        c^k * ((takeTags e p)ᵀ * S.matrix (N-k) * takeTags e p) X Y := by
    apply (segment_drop e S hf X Y).trans
    rw [taken_entry,box_apply]
    have h := prod_le_prod₀ (s:=univ)
      (fun (i : Fin k) _ => S.single_nn hf (tags e X i) (tags e Y i))
      (fun _ _ => hb _ _)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    apply (mul_le_mul_of_nonneg_right h (S.matrix_nn (rest e X) (rest e Y))).trans_eq
    unfold siteProd
    ring
  rw [cut_def,circle,circle,mul_sum]
  apply sum_le_sum
  intro π _
  rw [twisted,twisted,mul_sum]
  apply sum_le_sum
  intro X _
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
  exact sum_le_sum fun Y _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (he _ _) (hu _ _)

theorem circle_slab (T : Raw L N) (g r : ℝ) :
    circle (T * paths L N g r) = order N * (bare L N g r * stamped T).trace := by
  rw [circle_eq,closure,stamped,stamped,Matrix.mul_assoc,
    Matrix.mul_assoc T,show paths L N g r * B L N = B L N * bare L N g r from paths_acts _ _ _ _,
    ← Matrix.mul_assoc T,← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

end Dilute
