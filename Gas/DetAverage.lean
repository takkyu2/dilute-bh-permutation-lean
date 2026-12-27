module

public import Gas.DetPool

/-!
# Symmetry turns the signed sum into a determinant of averaged rows
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

variable {c : α → V} {D : Finset α} {w : Equiv.Perm α → ℝ}
omit [Fintype V] [DecidableEq V] in
theorem Symmetry.change (a : Symmetry c D w) (hi : i ∈ D) (hj : j ∈ D) (h : c i = c j)
    (f : Equiv.Perm α → ℝ) :
    ∑ π, w π * f (π * Equiv.swap i j) = ∑ π, w π * f π := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => ?_
  simp only [Equiv.coe_mulRight,a i hi j hj h]

omit [Fintype V] in
theorem Symmetry.one_row (a : Symmetry c D w) (ht : T ⊆ D) (hin : Set.InjOn c T)
    {U : Finset α} (hi : i ∈ T) (hu : i ∉ U) :
    ∑ π, w π * (partialRows c D T (insert i U) π).det =
      ∑ π, w π * (partialRows c D T U π).det := by
  let B := pool c D (c i)
  have he (π : Equiv.Perm α) : partialRows c D T (insert i U) π =
      (partialRows c D T U π).updateRow i (averageRow c D π (c i)) := by
    ext k l
    by_cases h : k = i
    · simp [h,partialRows,pick_apply,hi]
    rw [updateRow_ne h]
    simp [partialRows,pick_apply,h]
  have hb : (B.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr
    (card_pos.mpr ⟨i,(in_pool c D).mpr ⟨ht hi,rfl⟩⟩) : 0 < (B.card:ℝ)).ne'
  simp only [he,averageRow,det_updateRow_smul,det_linear,mul_left_comm (w _)
    (((pool c D (c i)).card:ℝ)⁻¹),← mul_sum]
  change ((B.card:ℝ)⁻¹ * ∑ π, w π * ∑ j ∈ B, _) = _
  simp_rw [mul_sum B]
  conv_lhs => arg 2;rw [sum_comm]
  have hf (j) (hj : j ∈ B) :
      (∑ π, w π * ((partialRows c D T U π).updateRow i (shift π j)).det) =
        ∑ π, w π * (partialRows c D T U π).det := by
    obtain ⟨hj',he'⟩ := (in_pool c D).mp hj
    simpa only [partial_swap c ht hin hi hu hj] using a.change (ht hi) hj' he'.symm
      (fun π => (partialRows c D T U π).det)
  rw [sum_congr rfl hf,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hb]

omit [Fintype V] in
theorem Symmetry.coefficients (a : Symmetry c D w) (ht : T ⊆ D) :
    ∑ π, w π * meanCoeff c D π T = ∑ π, w π * coeff π T := by
  by_cases hin : Set.InjOn c T
  · have claim (U : Finset α) (hu : U ⊆ T) :
        (∑ π, w π * (partialRows c D T U π).det) = ∑ π, w π * coeff π T := by
      induction U using Finset.induction_on with
      | empty => simp [partialRows,coeff]
      | @insert i U hi ih =>
        rw [a.one_row ht hin (hu (mem_insert_self _ _)) hi]
        exact ih ((subset_insert i _).trans hu)
    rw [← claim T (Subset.refl _)]
    apply sum_congr rfl
    intro π _
    have he : partialRows c D T T π = pick T (averageRow c D π ∘ c) eye := by
      ext i j
      by_cases h : i ∈ T <;> simp [partialRows,pick_apply,h]
    rw [he,meanCoeff]
  simp only [repeated c D _ hin,mul_zero,sum_const_zero]
  unfold Set.InjOn at hin
  push Not at hin
  obtain ⟨i,hi,j,hj,he,ne⟩ := hin
  have hh := a.change (ht hi) (ht hj) he (fun π => coeff π T)
  simp only [coeff_swap _ hi hj ne,mul_neg,sum_neg_distrib] at hh
  linarith only [hh]

omit [Fintype V] in
theorem Symmetry.weighted (a : Symmetry c D w) (F : Finset α → ℝ) :
    ∑ π, w π * (∑ T ∈ D.powerset, meanCoeff c D π T * F T) =
      ∑ π, w π * (∑ T ∈ D.powerset, coeff π T * F T) := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm,sum_comm (s:=univ) (t:=D.powerset)]
  exact sum_congr rfl fun T ht => by rw [← sum_mul,← sum_mul,a.coefficients (mem_powerset.mp ht)]

end Dilute.Route
