module

public import Gas.Boson
public import Gas.PoissonOverlap
public import Gas.ThermalLimit

/-!
# Public results for the microscopic permutation law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology MeasureTheory
namespace Dilute

variable {L N k : ℕ}

theorem named_probability (L N : ℕ) (g β : ℝ) (hg : 0 ≤ g) (hβ : 0 < β) :
    0 < totalMass L N g β ∧ (∀ π, 0 ≤ law L N g β π) ∧ (∑ π, law L N g β π) = 1 ∧
      ∀ π σ : Perm N, law L N g β (σ * π * σ⁻¹) = law L N g β π :=
  ⟨norm_pos L N g β,law_nn hg hβ.le,law_sum L N g β,
    fun π σ => congrArg (· / totalMass L N g β) (mass_conj hg hβ σ π)⟩

theorem two_names {g β : ℝ} (hL : 16 ≤ side L) (hg : 0 ≤ g) (hβ : side L^2 ≤ β)
    (i j : Fin N) (ne : i ≠ j) :
    1/2 * Real.exp (-swapCost L N g) ≤ pairProb L g β i j :=
  pair_lower hL hg hβ ne

theorem diffusion_examples (g : ℝ) (hg : 0 ≤ g) (b : ℝ) (hb : 0 < b) :
    let r : Run := ⟨id,fun n => n+3,fun _ => g,fun n => b*side n^2⟩
    Diffusive r ∧ AsRatio r (some b) :=
  nontrivial_examples g hg b hb

/-- Total variation convergence on all N names to the ideal gas at the same L, N, and β. -/
theorem B13 (r : Run) (h : Diffusive r) :
    Tendsto (fun n => tv (r.distribution n) (law (r.L n) (r.N n) 0 (r.β n))) atTop (𝓝 0) := by
  obtain ⟨D,a⟩ := h.parameters
  exact a.full_tv

/-- The limiting ranked partition is well defined with full mass. -/
theorem stick_partition :
    (∀ M : Pieces, ∀ i, sortMass M i = ranked M i) ∧
    (∀ u, Tendsto (fun k => gem k u) atTop (𝓝 (pd u))) ∧
    (∀ u, (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i)) ∧
    (∀ᵐ u ∂uniforms, ‖pd u‖ = 1) :=
  ⟨sortMass_apply,gem_limit,pd_order,pd_normalized⟩

/-- Joint convergence of short cycle counts and ranked cycle fractions in ℕ^k × ℓ¹. -/
theorem short_long (r : Run) (h : Diffusive r) (b : Option ℝ) (hb : AsRatio r b) (k : ℕ) :
    (∀ m, 0 ≤ jointPoisson (means b k) m) ∧ HasSum (jointPoisson (means b k)) 1 ∧
    ∀ f : BoundedContinuousFunction (Observation k) ℝ,
      Tendsto (fun n => ∑ π, r.distribution n π * f (recorded k π)) atTop
        (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => f (m,v)))) := by
  obtain ⟨D,a⟩ := h.parameters
  exact ⟨joint_nn (hb.nn k),joint_sum (hb.nn k),a.F1 hb⟩

theorem distance_from_uniform (r : Run) (h : Diffusive r) (b : Option ℝ) (hb : AsRatio r b) :
    Tendsto (fun n => tv (r.distribution n) (equally (r.N n))) atTop (𝓝 (productGap b/2)) ∧
    productGap none = 0 ∧ (∀ t : ℝ, 0 < t → 0 < productGap (some t)) := by
  obtain ⟨D,a⟩ := h.parameters
  exact ⟨a.uniform_distance hb,gap_infinity,fun _ => gap_positive⟩

theorem deleting_names (e : Fin k ↪ Fin N) (π : Perm N) : ∃! σ, Induces e π σ :=
  unique_induced e π

theorem induced_uniform (r : Run) (h : Diffusive r ∨ ∃ d, Growing r d) : Tagged r := by
  rcases h with h|⟨_,h⟩
  · exact h.tags
  exact h.tags

theorem below_diffusion :
    Growing fastRun (fun n => n) ∧ Tendsto fastRun.ratio atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, fastRun.β n * (fastRun.N n:ℝ) / side (fastRun.L n)^3 = 1 :=
  fast_growing

theorem canonical_trace (L N : ℕ) (g β : ℝ) :
    (symBasis L N)ᵀ * symBasis L N = 1 ∧
    totalMass L N g β = (N.factorial:ℝ) *
      (NormedSpace.exp ((-β) • ((symBasis L N)ᵀ * H L N g * symBasis L N))).trace :=
  trace_identity L N g β

theorem ideal_cycles (L : ℕ) {β : ℝ} (hβ : 0 < β) (π : Perm N) :
    mass L 0 β π = ((profile π).map fun j : ℕ =>
      ∑ p : Site L, Real.exp (-(j*β) * ∑ a, (2 - 2*(ZMod.stdAddChar (p a)).re))).prod :=
  ideal_identity L hβ π

theorem zero_temperature (L N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun β => law L N g β) atTop (𝓝 (equally N)) ∧ lawAt L N g 0 = equally N :=
  at_zero L N hg

theorem diffusion_cycles (r : Run) (a : Diffusive r) :
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i j : Fin (r.N n), i ≠ j →
      |sameProb (r.distribution n) i j - 1/2| < ε) ∧
    ∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun n => ∑ π, r.distribution n π * f (fractions (r.N n) (profile π)))
        atTop (𝓝 (PDmean f)) :=
  Diffusive.cycles r a

/-- Fixed tags in the full temperature window, including zero. -/
theorem K10 {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (N n),
      tv (deletedLaw (lawAt (L n) (N n) (g n) (T n)) e) (equally k) < ε :=
  a.tags k hε

theorem K11_pair {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i j : Fin (N n), i ≠ j →
      |sameProb (lawAt (L n) (N n) (g n) (T n)) i j - 1/2| < ε :=
  a.pair hε

theorem K11_ranked {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (hn : Tendsto N atTop atTop) (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (fractions (N n) (profile π)))
      atTop (𝓝 (PDmean f)) :=
  a.PD hn f

/-- Uniform finite-box statement. The thresholds are independent of the box and all tags. -/
theorem K12 (G Θ : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (lawAt L N g T) e) (equally k) < ε :=
  finite_window G Θ k hε

theorem K12_pair (G Θ : ℝ) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ i j : Fin N, i ≠ j → 1/4 ≤ sameProb (lawAt L N g T) i j :=
  window_quarter G Θ

/-- The sequence g = 1, N = ℓ², T = 1/ℓ lies outside every auxiliary Growing regime. -/
theorem power_example :
    Mesoscopic powerRun.L powerRun.N powerRun.g (fun n => (side n)⁻¹) (fun n => Real.sqrt (side n)) ∧
    Tendsto powerRun.N atTop atTop ∧ Tendsto powerRun.ratio atTop (𝓝 0) ∧
    ¬∃ d, Growing powerRun d :=
  power_result

theorem finite_gap {t : ℝ} (ht : 0 < t) :
    Summable (extraMean t) ∧ 0 < productGap (some t) / 2 ∧
    productGap (some t) / 2 ≤ 1 - Real.exp (-(∑' n, extraMean t n)) ∧
    1 - Real.exp (-(∑' n, extraMean t n)) < 1 :=
  overlap_bound ht

/-- Absolute temperature formulation, allowing any number of exactly zero entries. -/
theorem thermal_diffusion {L N : ℕ → ℕ} {g T : ℕ → ℝ} (a : DiffusiveAt L N g T) :
    Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (lawAt (L n) (N n) 0 (T n))) atTop (𝓝 0) ∧
    ∀ c : ℝ, Tendsto (fun n => T n * side (L n)^2) atTop (𝓝 c) →
      let b := if c = 0 then none else some c⁻¹
      Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (equally (N n)))
        atTop (𝓝 (productGap b / 2)) ∧
      ∀ (k : ℕ) (f : BoundedContinuousFunction (Observation k) ℝ),
        Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (recorded k π)) atTop
          (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => f (m,v)))) :=
  absolute_results a

end Dilute
