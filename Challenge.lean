module

public import Mathlib

/-!
# Named cycle laws in the dilute three-dimensional Bose–Hubbard gas

Hopping equals one and the side of the torus is ℓ = L+3. Every slot is named.
The additive constant 6N in H cancels from normalized thermal weights. Repeated
sites are allowed. The ratio β/ℓ² may oscillate in the total variation theorem.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology MeasureTheory
namespace Dilute

abbrev Site (L : ℕ) := Fin 3 → ZMod (L+3)
abbrev Config (L N : ℕ) := Fin N → Site L
abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)
abbrev side (L : ℕ) : ℝ := (L : ℝ) + 3

variable {L N k : ℕ}

def contact (X : Config L N) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else if X i = X j then 1 else 0) / 2

def bonds (x y : Site L) : ℝ := ∑ a : Fin 3,
  ((if x + Pi.single a 1 = y then 1 else 0) + (if x - Pi.single a 1 = y then 1 else 0) : ℝ)

def H (L N : ℕ) (g : ℝ) : Matrix (Config L N) (Config L N) ℝ :=
  diagonal (fun X => g * contact X + 6*N) - Matrix.of fun X Y =>
    ∑ i, if Function.update X i (Y i) = Y then bonds (X i) (Y i) else 0

def mass (L : ℕ) (g β : ℝ) (π : Perm N) : ℝ :=
  ∑ X, NormedSpace.exp ((-β) • H L N g) X (X ∘ π)

def totalMass (L N : ℕ) (g β : ℝ) := ∑ π : Perm N, mass L g β π

def law (L N : ℕ) (g β : ℝ) (π : Perm N) : ℝ :=
  mass L g β π / totalMass L N g β

def order (N : ℕ) : ℝ := Fintype.card (Perm N)
def equally (N : ℕ) : Perm N → ℝ := fun _ => (order N)⁻¹
def tv (p q : Perm N → ℝ) : ℝ := (∑ π, |p π - q π|) / 2

def pairProb (L : ℕ) (g β : ℝ) (i j : Fin N) : ℝ :=
  ∑ π : Perm N, if π.SameCycle i j then law L N g β π else 0

def swapCost (L N : ℕ) (g : ℝ) : ℝ :=
  let A := g * N / side L
  0.02 + 3 * (2.1*g + 1.5*A*(1+A))

structure Run where
  L : ℕ → ℕ
  N : ℕ → ℕ
  g : ℕ → ℝ
  β : ℕ → ℝ

def Run.distribution (r : Run) (n : ℕ) := law (r.L n) (r.N n) (r.g n) (r.β n)
def Run.ratio (r : Run) (n : ℕ) := r.β n / side (r.L n)^2

def Diffusive (r : Run) : Prop :=
  Tendsto r.L atTop atTop ∧ Tendsto r.N atTop atTop ∧
  ∃ G A b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ n in atTop,
    0 ≤ r.g n ∧ r.g n ≤ G ∧ r.g n * r.N n / side (r.L n) ≤ A ∧
    (r.N n:ℝ) / side (r.L n)^3 ≤ ((2:ℕ):ℝ) ∧ b₀ ≤ r.ratio n

/-- none denotes a limit of +∞. -/
def AsRatio (r : Run) : Option ℝ → Prop
  | some b => 0 < b ∧ Tendsto r.ratio atTop (𝓝 b)
  | none => Tendsto r.ratio atTop atTop

abbrev Shape := Multiset ℕ
abbrev Counts (k : ℕ) := Fin k → ℕ
def profile (π : Perm N) : Shape := π.partition.parts
def lengthOf (i : Fin k) := i.val + 1
def counts (k : ℕ) (M : Shape) : Counts k := fun i => M.count (lengthOf i)

def theta (u : ℝ) := ∑' z : ℤ × ℤ × ℤ,
  Real.exp (-4 * Real.pi^2 * u * ((z.1:ℝ)^2 + (z.2.1:ℝ)^2 + (z.2.2:ℝ)^2))

def modeLimit (b : Option ℝ) (j : ℕ) : ℝ :=
  match b with
  | some t => theta (j*t)
  | none => 1

def intensityAt (b : Option ℝ) (j : ℕ) : ℝ := modeLimit b j / j
def means (b : Option ℝ) (k : ℕ) : Fin k → ℝ := fun i => intensityAt b (lengthOf i)
def powers (u : ℝ) (m : ℕ) := u^m/m.factorial
def poisson (u : ℝ) (m : ℕ) := powers u m * Real.exp (-u)
def jointPoisson (μ : Fin k → ℝ) (m : Counts k) := ∏ i, poisson (μ i) (m i)

def countGap (b : Option ℝ) (k : ℕ) (m : Counts k) :=
  |jointPoisson (means b k) m - jointPoisson (means none k) m|

def productGap (b : Option ℝ) := ⨆ k : ℕ, ∑' m, countGap b k m

def extraMean (t : ℝ) (n : ℕ) := intensityAt (some t) (n+1) - intensityAt none (n+1)

abbrev Pieces := Multiset ℝ
abbrev Masses := ↥(lp (fun _ : ℕ => ℝ) 1)
abbrev Observation (k : ℕ) := Counts k × Masses

def ranked (M : Pieces) (i : ℕ) : ℝ := (M.sort (· ≥ ·)).getD i 0
def pack (v : ℕ → ℝ) : Masses := if h : Memℓp v 1 then ⟨v,h⟩ else 0
def sortMass (M : Pieces) := pack (ranked M)
def lengths (a : ℝ) (M : Shape) : Pieces := M.map (fun j : ℕ => (j:ℝ) * a)
def fractions (N : ℕ) (M : Shape) := sortMass (lengths (N:ℝ)⁻¹ M)
def recorded (k : ℕ) (π : Perm N) : Observation k :=
  (counts k (profile π), fractions N (profile π))

section
open scoped unitInterval

abbrev Draws := ℕ → I
def uniforms : Measure Draws := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
def laterDraws (u : Draws) : Draws := fun i => u (i+1)

def sticks : ℕ → ℝ → Draws → Pieces :=
  Nat.rec (motive := fun _ => ℝ → Draws → Pieces) (fun _ _ => 0)
    (fun _ next x u => (x*(u 0:ℝ)) ::ₘ next (x*(1-(u 0:ℝ))) (laterDraws u))

def gem (k : ℕ) (u : Draws) : Masses := sortMass (sticks k 1 u)
def pd (u : Draws) : Masses := limUnder atTop (fun k => gem k u)
def PDmean (f : Masses → ℝ) := ∫ u, f (pd u) ∂uniforms

end

def Arc {α : Type} (π : Equiv.Perm α) (S : Set α) (x y : α) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (π^n) x = y ∧ ∀ d : ℕ, 0 < d → d < n → (π^d) x ∉ S

def Induces {α γ : Type} (e : γ ↪ α) (π : Equiv.Perm α) (σ : Equiv.Perm γ) :=
  ∀ i, Arc π (Set.range e) (e i) (e (σ i))

def deletedLaw (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (σ : Perm k) :=
  ∑ π : Perm N, if Induces e π σ then p π else 0

def Tagged (r : Run) : Prop := ∀ (k : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (r.N n), tv (deletedLaw (r.distribution n) e) (equally k) < ε

def Growing (r : Run) (d : ℕ → ℝ) : Prop :=
  Tendsto d atTop atTop ∧ ∀ᶠ n in atTop,
    0 ≤ r.g n ∧ r.g n ≤ d n ∧ r.g n * r.N n / side (r.L n) ≤ d n ∧
    (r.N n:ℝ) / side (r.L n)^3 ≤ ((2:ℕ):ℝ) ∧ side (r.L n)^2 ≤ d n * r.β n ∧
    Real.exp (Real.exp (d n ^ 38)) ≤ r.N n

def fastBox (n : ℕ) : ℕ := ⌈Real.exp (Real.exp ((n:ℝ)^38))⌉₊
def fastRun : Run := ⟨fastBox,fun n => n*(fastBox n+3),fun _ => 1,fun n => side (fastBox n)^2/n⟩

/-- Orthonormal orbit sums on all multisets of N sites, with repetitions. -/
def symBasis (L N : ℕ) : Matrix (Config L N) (Sym (Site L) N) ℝ :=
  Matrix.of fun X m =>
    if Sym.ofVector (List.Vector.ofFn X) = m then
      (Real.sqrt (Nat.card {Y : Config L N // Sym.ofVector (List.Vector.ofFn Y) = m}))⁻¹
    else 0

/-- At T = 0 take the fixed-volume limit of the normalized microscopic law. -/
def lawAt (L N : ℕ) (g T : ℝ) : Perm N → ℝ :=
  if T = 0 then limUnder atTop (fun β => law L N g β) else law L N g T⁻¹

def InWindow (L N : ℕ) (g T h G Θ : ℝ) : Prop :=
  let ρ := (N:ℝ) / side L^3
  0 < g ∧ g ≤ G ∧ 0 < ρ ∧ ρ ≤ ((2:ℕ):ℝ) ∧ 0 < h ∧ h^2 * (g*ρ) = 1 ∧ 0 ≤ T ∧ T ≤ Θ*(g*ρ)

def Mesoscopic (L N : ℕ → ℕ) (g T h : ℕ → ℝ) : Prop :=
  Tendsto h atTop atTop ∧
  Tendsto (fun n => Real.log (side (L n)) / ((N n:ℝ) / side (L n)^3 * h n^3)) atTop (𝓝 0) ∧
  ∃ G Θ : ℝ, ∀ᶠ n in atTop, InWindow (L n) (N n) (g n) (T n) (h n) G Θ

def sameProb (p : Perm N → ℝ) (i j : Fin N) := ∑ π, if π.SameCycle i j then p π else 0

def powerRun : Run := ⟨id,fun n => (n+3)^2,fun _ => 1,side⟩

def DiffusiveAt (L N : ℕ → ℕ) (g T : ℕ → ℝ) : Prop :=
  Tendsto L atTop atTop ∧ Tendsto N atTop atTop ∧
  ∃ G A C : ℝ, ∀ᶠ n in atTop,
    0 ≤ g n ∧ g n ≤ G ∧ g n * N n / side (L n) ≤ A ∧
    (N n:ℝ) / side (L n)^3 ≤ ((2:ℕ):ℝ) ∧ 0 ≤ T n ∧ T n * side (L n)^2 ≤ C

theorem named_probability (L N : ℕ) (g β : ℝ) (hg : 0 ≤ g) (hβ : 0 < β) :
    0 < totalMass L N g β ∧ (∀ π, 0 ≤ law L N g β π) ∧ (∑ π, law L N g β π) = 1 ∧
      ∀ π σ : Perm N, law L N g β (σ * π * σ⁻¹) = law L N g β π := by sorry

theorem two_names {g β : ℝ} (hL : 16 ≤ side L) (hg : 0 ≤ g) (hβ : side L^2 ≤ β)
    (i j : Fin N) (ne : i ≠ j) :
    1/2 * Real.exp (-swapCost L N g) ≤ pairProb L g β i j := by sorry

theorem diffusion_examples (g : ℝ) (hg : 0 ≤ g) (b : ℝ) (hb : 0 < b) :
    let r : Run := ⟨id,fun n => n+3,fun _ => g,fun n => b*side n^2⟩
    Diffusive r ∧ AsRatio r (some b) := by sorry

/-- Total variation convergence on all N names to the ideal gas at the same L, N, and β. -/
theorem B13 (r : Run) (h : Diffusive r) :
    Tendsto (fun n => tv (r.distribution n) (law (r.L n) (r.N n) 0 (r.β n))) atTop (𝓝 0) := by sorry

/-- The limiting ranked partition is well defined with full mass. -/
theorem stick_partition :
    (∀ M : Pieces, ∀ i, sortMass M i = ranked M i) ∧
    (∀ u, Tendsto (fun k => gem k u) atTop (𝓝 (pd u))) ∧
    (∀ u, (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i)) ∧
    (∀ᵐ u ∂uniforms, ‖pd u‖ = 1) := by sorry

/-- Joint convergence of short cycle counts and ranked cycle fractions in ℕ^k × ℓ¹. -/
theorem short_long (r : Run) (h : Diffusive r) (b : Option ℝ) (hb : AsRatio r b) (k : ℕ) :
    (∀ m, 0 ≤ jointPoisson (means b k) m) ∧ HasSum (jointPoisson (means b k)) 1 ∧
    ∀ f : BoundedContinuousFunction (Observation k) ℝ,
      Tendsto (fun n => ∑ π, r.distribution n π * f (recorded k π)) atTop
        (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => f (m,v)))) := by sorry

theorem distance_from_uniform (r : Run) (h : Diffusive r) (b : Option ℝ) (hb : AsRatio r b) :
    Tendsto (fun n => tv (r.distribution n) (equally (r.N n))) atTop (𝓝 (productGap b/2)) ∧
    productGap none = 0 ∧ (∀ t : ℝ, 0 < t → 0 < productGap (some t)) := by sorry

theorem deleting_names (e : Fin k ↪ Fin N) (π : Perm N) : ∃! σ, Induces e π σ := by sorry

theorem induced_uniform (r : Run) (h : Diffusive r ∨ ∃ d, Growing r d) : Tagged r := by sorry

theorem below_diffusion :
    Growing fastRun (fun n => n) ∧ Tendsto fastRun.ratio atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, fastRun.β n * (fastRun.N n:ℝ) / side (fastRun.L n)^3 = 1 := by sorry

theorem canonical_trace (L N : ℕ) (g β : ℝ) :
    (symBasis L N)ᵀ * symBasis L N = 1 ∧
    totalMass L N g β = (N.factorial:ℝ) *
      (NormedSpace.exp ((-β) • ((symBasis L N)ᵀ * H L N g * symBasis L N))).trace := by sorry

theorem ideal_cycles (L : ℕ) {β : ℝ} (hβ : 0 < β) (π : Perm N) :
    mass L 0 β π = ((profile π).map fun j : ℕ =>
      ∑ p : Site L, Real.exp (-(j*β) * ∑ a, (2 - 2*(ZMod.stdAddChar (p a)).re))).prod := by sorry

theorem zero_temperature (L N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun β => law L N g β) atTop (𝓝 (equally N)) ∧ lawAt L N g 0 = equally N := by sorry

theorem diffusion_cycles (r : Run) (a : Diffusive r) :
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i j : Fin (r.N n), i ≠ j →
      |sameProb (r.distribution n) i j - 1/2| < ε) ∧
    ∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun n => ∑ π, r.distribution n π * f (fractions (r.N n) (profile π)))
        atTop (𝓝 (PDmean f)) := by sorry

/-- Fixed tags in the full temperature window, including zero. -/
theorem K10 {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (N n),
      tv (deletedLaw (lawAt (L n) (N n) (g n) (T n)) e) (equally k) < ε := by sorry

theorem K11_pair {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i j : Fin (N n), i ≠ j →
      |sameProb (lawAt (L n) (N n) (g n) (T n)) i j - 1/2| < ε := by sorry

theorem K11_ranked {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (hn : Tendsto N atTop atTop) (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (fractions (N n) (profile π)))
      atTop (𝓝 (PDmean f)) := by sorry

/-- Uniform finite-box statement. The thresholds are independent of the box and all tags. -/
theorem K12 (G Θ : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (lawAt L N g T) e) (equally k) < ε := by sorry

theorem K12_pair (G Θ : ℝ) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ i j : Fin N, i ≠ j → 1/4 ≤ sameProb (lawAt L N g T) i j := by sorry

/-- The sequence g = 1, N = ℓ², T = 1/ℓ lies outside every auxiliary Growing regime. -/
theorem power_example :
    Mesoscopic powerRun.L powerRun.N powerRun.g (fun n => (side n)⁻¹) (fun n => Real.sqrt (side n)) ∧
    Tendsto powerRun.N atTop atTop ∧ Tendsto powerRun.ratio atTop (𝓝 0) ∧
    ¬∃ d, Growing powerRun d := by sorry

theorem finite_gap {t : ℝ} (ht : 0 < t) :
    Summable (extraMean t) ∧ 0 < productGap (some t) / 2 ∧
    productGap (some t) / 2 ≤ 1 - Real.exp (-(∑' n, extraMean t n)) ∧
    1 - Real.exp (-(∑' n, extraMean t n)) < 1 := by sorry

/-- Absolute temperature formulation, allowing any number of exactly zero entries. -/
theorem thermal_diffusion {L N : ℕ → ℕ} {g T : ℕ → ℝ} (a : DiffusiveAt L N g T) :
    Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (lawAt (L n) (N n) 0 (T n))) atTop (𝓝 0) ∧
    ∀ c : ℝ, Tendsto (fun n => T n * side (L n)^2) atTop (𝓝 c) →
      let b := if c = 0 then none else some c⁻¹
      Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (equally (N n)))
        atTop (𝓝 (productGap b / 2)) ∧
      ∀ (k : ℕ) (f : BoundedContinuousFunction (Observation k) ℝ),
        Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (recorded k π)) atTop
          (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => f (m,v)))) := by sorry

end Dilute
