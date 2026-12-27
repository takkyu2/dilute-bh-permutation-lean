module

public import Gas.Aligned

/-!
# A closed family of comparison inequalities for central measures
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Regular (p b : Perm N → ℝ) (A E : ℝ) : Prop where
  one : 1 ≤ A
  positive : ∀ π, 0 ≤ p π
  central : Central p
  nn : ∀ π, 0 ≤ b π
  invariant : Central b
  small : ∑ π, b π ≤ E
  step : ∀ π (s : Switch N), p (π*s.flip) ≤ A * p π + b (π*s.flip)
  slope : Slope p b A

variable {p b : Perm N → ℝ} {A E : ℝ}

theorem Regular.divide (r : Regular p b A E) {c : ℝ} (hc : 0 < c) :
    Regular (fun π => p π / c) (fun π => b π / c) A (E / c) where
  one := r.one
  positive π := div_nonneg (r.positive _) hc.le
  central _ _ h := congrArg (· / c) (r.central h)
  nn π := div_nonneg (r.nn _) hc.le
  invariant _ _ h := congrArg (· / c) (r.invariant h)
  small := by rw [← sum_div];exact (div_le_div_iff_of_pos_right hc).mpr r.small
  step π s := by
    rw [← mul_div_assoc,← add_div]
    exact (div_le_div_iff_of_pos_right hc).mpr (r.step π s)
  slope := by
    intro k π J ha i
    dsimp only
    rw [← sub_div,abs_div,abs_of_pos hc,← add_div,← add_div,← mul_div_assoc,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    exact (div_le_div_iff_of_pos_right hc).mpr (r.slope ha i)

theorem regular_limit {P : ℕ → Perm N → ℝ}
    (hp : ∀ π, Tendsto (fun n => P n π) atTop (𝓝 (p π)))
    (h : ∀ᶠ n in atTop, ∃ b, Regular (P n) b A E) : ∃ b, Regular p b A E := by
  let B (n : ℕ) := if h : ∃ b, Regular (P n) b A E then h.choose else 0
  have he : ∀ᶠ n in atTop, Regular (P n) (B n) A E := h.mono fun n hn => by
    rw [show B n = hn.choose by simp only [B,dite_eq_left hn]]
    exact hn.choose_spec
  have hb : ∀ᶠ n in atTop, B n ∈ Set.Icc 0 (fun _ => E) := by
    filter_upwards [he] with n r
    exact ⟨r.nn,fun π => (single_le_sum (s := univ) (f := B n) (fun _ _ => r.nn _)
      (mem_univ π)).trans r.small⟩
  obtain ⟨b,hb',u,hu,hlim⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hq (π) := (hp π).comp hu.tendsto_atTop
  have hl := tendsto_pi_nhds.mp hlim
  have hv := hu.tendsto_atTop.eventually he
  obtain ⟨n,hn⟩ := hv.exists
  refine ⟨b,hn.one,fun π => le_of_tendsto_of_tendsto tendsto_const_nhds (hq π)
    (hv.mono fun _ r => r.positive _),?_,hb'.1,?_,?_,?_,?_⟩
  · intro π σ hσ
    exact tendsto_nhds_unique_of_eventuallyEq (hq π) (hq σ) (hv.mono fun _ r => r.central hσ)
  · intro π σ hσ
    exact tendsto_nhds_unique_of_eventuallyEq (hl π) (hl σ) (hv.mono fun _ r => r.invariant hσ)
  · exact le_of_tendsto (tendsto_finsetSum univ fun π _ => hl π) (hv.mono fun _ r => r.small)
  · intro π s
    exact le_of_tendsto_of_tendsto (hq _) (((hq π).const_mul A).add (hl _))
      (hv.mono fun _ r => r.step π s)
  intro k π J ha i
  exact le_of_tendsto_of_tendsto ((((hq (π*(J i).flip)).sub (hq π)).abs).const_mul (k:ℝ))
    ((((hq π).add (hq _)).const_mul A).add (((hl π).add (hl _)).const_mul (k*A)))
      (hv.mono fun _ r => r.slope ha i)

end Dilute
