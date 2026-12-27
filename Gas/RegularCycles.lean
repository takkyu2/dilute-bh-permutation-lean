module

public import Gas.PowerBox

/-!
# The same two conclusions at oscillating diffusion ratios, and a finite quarter bound
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute



theorem Diffusive.cycles (r : Run) (a : Diffusive r) :
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i j : Fin (r.N n), i ≠ j →
      |sameProb (r.distribution n) i j - 1/2| < ε) ∧
    ∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun n => ∑ π, r.distribution n π * f (fractions (r.N n) (profile π)))
        atTop (𝓝 (PDmean f)) := by
  obtain ⟨D,b⟩ := a.parameters
  have ht : UniformSamples r.distribution := fun k {_} he => a.tags k _ he
  have hh : CentralSequence r.distribution := by
    filter_upwards [b.scale,b.central] with n hn hc
    exact ⟨law_nn hn.repulsive hn.warm.le,law_sum _ _ _ _,hc⟩
  refine ⟨?_,ht.PD hh b.number⟩
  intro ε he
  filter_upwards [ht 2 (half_pos he)] with n hn
  intro i j hij
  let e : Fin 2 ↪ Fin (r.N n) := ⟨![i,j],by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hij,hij.symm]⟩
  exact lt_of_le_of_lt (Sample.pair_estimate _ e (by decide : (0:Fin 2) ≠ 1))
    (by linarith only [hn e])

theorem window_quarter (G Θ : ℝ) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ i j : Fin N, i ≠ j → 1/4 ≤ sameProb (lawAt L N g T) i j := by
  obtain ⟨H,hH,c,hc,ht⟩ := finite_window G Θ 2 (by norm_num : (0:ℝ) < 1/8)
  refine ⟨H,hH,c,hc,?_⟩
  intro L N g T h a hh hl i j hij
  let e : Fin 2 ↪ Fin N := ⟨![i,j],by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hij,hij.symm]⟩
  have he : |sameProb (lawAt L N g T) i j - 1/2| < 1/4 :=
    lt_of_le_of_lt (Sample.pair_estimate _ e (by decide : (0:Fin 2) ≠ 1))
      (by linarith only [ht a hh hl e])
  linarith only [(abs_lt.mp he).1]

end Dilute
