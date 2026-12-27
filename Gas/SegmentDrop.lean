module

public import Gas.Box

/-!
# Removing the marked paths of a segment and retaining the interacting complement
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} (e : Slots N k) (S : Segment L Ω)

def markedPart (w : Family Ω N) : Family Ω k := w ∘ e ∘ Sum.inl
def unmarkedPart (w : Family Ω N) : Family Ω (N-k) := w ∘ e ∘ Sum.inr

theorem unmarked_cost (w : Family Ω N) :
    pairSum S.cost (unmarkedPart e w) ≤ pairSum S.cost w := by
  unfold pairSum unmarkedPart
  apply div_le_div_of_nonneg_right _ zero_le_two
  conv_rhs => rw [sum_slots e]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> first | exact le_rfl | exact S.repels _ _
  apply sum_le_sum
  intro i _
  conv_rhs => rw [sum_slots e]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => by split <;> first | exact le_rfl | exact S.repels _ _
  simp

variable [Fintype Ω]

theorem sum_family (f : Family Ω k → ℝ) (h : Family Ω (N-k) → ℝ) :
    (∑ w, f (markedPart e w) * h (unmarkedPart e w)) = (∑ u, f u) * ∑ v, h v := by
  let E := (Equiv.arrowCongr e.symm (Equiv.refl Ω)).trans
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (N-k)) Ω)
  rw [Fintype.sum_equiv E (fun w => f (markedPart e w) * h (unmarkedPart e w)) (fun z => f z.1 * h z.2) (fun _ => rfl),Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]

theorem single_product (X Y : Config L k) (f : Ω → ℝ) :
    liftAll k (S.single f) X Y = ∑ w : Family Ω k, ∏ i, S.trialPath f (X i) (Y i) (w i) :=
  Fintype.prod_sum (κ:= fun _ : Fin k => Ω) fun i => S.trialPath f (X i) (Y i)

omit [Fintype Ω] in
theorem trial_product (X Y : Config L k) (f : Ω → ℝ) (w : Family Ω k) :
    (∏ i, S.trialPath f (X i) (Y i) (w i)) =
    if X = S.start w ∧ Y = S.finish w then (∏ i, f (w i)) * ∏ i, S.w (w i) else 0 := by
  simp only [Segment.trialPath, prod_ite_zero, mem_univ, forall_const,prod_mul_distrib,
    forall_and, ← funext_iff,Segment.start,Segment.finish,Function.comp_def]
  congr 1

theorem segment_drop {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i) (X Y : Config L N) :
    S.measure N (fun w => ∏ i, f (markedPart e w i)) X Y ≤
      box e (liftAll k (S.single f)) (S.matrix (N-k)) X Y := by
  rw [box_apply,single_product,Segment.matrix,of_apply,← sum_family e,Segment.measure_apply]
  apply sum_le_sum
  intro w _
  rw [trial_product,Segment.fixed]
  split
  next hx =>
    have hu : tags e X = S.start (markedPart e w) ∧ tags e Y = S.finish (markedPart e w) :=
      by rw [hx.1,hx.2]; exact ⟨rfl,rfl⟩
    have hv : rest e X = S.start (unmarkedPart e w) ∧ rest e Y = S.finish (unmarkedPart e w) :=
      by rw [hx.1,hx.2]; exact ⟨rfl,rfl⟩
    rw [ite_eq_left hu,Segment.fixed,ite_eq_left hv,Segment.value,Segment.value,prod_slots e
      (fun i => S.w (w i))]
    simp only [markedPart,unmarkedPart,Function.comp_apply,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (unmarked_cost e S w)))
      (prod_nonneg fun _ _ => S.nonneg _)) (prod_nonneg fun _ _ => S.nonneg _))
      (prod_nonneg fun _ _ => hf _)
  rw [mul_zero]
  apply mul_nonneg _ (S.fixed_nn _ _ _)
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => S.nonneg _)
  exact le_rfl

end Dilute
