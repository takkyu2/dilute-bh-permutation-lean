module

public import Gas.JointAtom

/-!
# A bounded Lipschitz criterion with tests in the unit interval
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X} {f : X → ℝ}

theorem int_unit (hc : Continuous f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (μ : ProbabilityMeasure X) : Integrable f μ :=
  Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2)

theorem unit_criterion [Nonempty X] (h : ∀ (g : X → ℝ) (C : ℝ), Continuous g →
    (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → 0 ≤ C → (∀ x y, |g x - g y| ≤ C * dist x y) →
    Tendsto (fun n => ∫ x, g x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨B,hb⟩ ⟨L,hl⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  have hb' : 0 ≤ B := dist_nonneg.trans (hb z z)
  let a := 2*(B+1)
  let c := B-f z
  have ha : 0 < a := by unfold a;positivity
  let g (x) := (f x + c) / a
  have hc : Continuous g := (hl.continuous.add continuous_const).div_const _
  have hm (x) : g x ∈ Set.Icc (0:ℝ) 1 := by
    have hu := hb x z
    rw [Real.dist_eq,abs_le] at hu
    unfold g c
    exact ⟨div_nonneg (by linarith) ha.le,(div_le_one ha).mpr (by unfold a;linarith)⟩
  have hg (x y) : |g x - g y| ≤ (L:ℝ) / a * dist x y := by
    unfold g
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos ha,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rw [← Real.dist_eq];exact hl.dist_le_mul _ _) ha.le
  have he (p : ProbabilityMeasure X) : (∫ x, g x ∂(p : Measure X))*a - c =
      ∫ x, f x ∂(p : Measure X) := by
    have hz : (∫ _ : X, c ∂(p : Measure X)) = c := by simp
    rw [← integral_mul_const,← hz]
    rw [← integral_sub ((int_unit hc hm p).mul_const _) (integrable_const _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [g];rw [div_mul_cancel₀ _ ha.ne',add_sub_cancel_right]
  have ht := ((h g _ hc hm (by positivity) hg).mul_const a).sub_const c
  simp_rw [he] at ht
  exact ht

end Dilute
