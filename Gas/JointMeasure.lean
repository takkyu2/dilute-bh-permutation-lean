module

public import Gas.JointAtom

/-!
# The two joint probability measures and their integration formulas
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory

abbrev Observation (k : ℕ) := Counts k × Masses

def recorded (k : ℕ) (π : Perm N) : Observation k :=
  (counts k (profile π), fractions N (profile π))

def pairDraw (m : Counts k) (u : Draws) : Observation k := (m,pd u)

/-- The fallback is immaterial for limits with eventually physical parameters. -/
def asProb {X : Type} [MeasurableSpace X] [Nonempty X] (μ : Measure X) :
    ProbabilityMeasure X :=
  if h : IsProbabilityMeasure μ then @Measure.toProbabilityMeasure X _ μ h else (Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure

def mixture {X ι : Type} [MeasurableSpace X] [Nonempty X]
    (p : ι → ℝ) (Y : ι → Draws → X) : ProbabilityMeasure X :=
  asProb (Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i))

def observed (k : ℕ) (p : Perm N → ℝ) := mixture p (fun π _ => recorded k π)

def independent (b : Option ℝ) (k : ℕ) := mixture (jointPoisson (means b k)) pairDraw

theorem mixture_eq {X ι : Type} [MeasurableSpace X] [Nonempty X]
    {p : ι → ℝ} {Y : ι → Draws → X} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hy : ∀ i, Measurable (Y i)) :
    (mixture p Y : Measure X) = Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i) := by
  have h : IsProbabilityMeasure
      (Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i)) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply,smul_eq_mul,Measure.map_apply (hy _) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable,hs.tsum_eq,ENNReal.ofReal_one]
  unfold mixture asProb
  split
  · rfl
  contradiction

theorem mixture_integral {X ι : Type} [MeasurableSpace X] [Nonempty X]
    {p : ι → ℝ} {Y : ι → Draws → X} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hy : ∀ i, Measurable (Y i))
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (mixture p Y)) :
    HasSum (fun i => p i * ∫ u, f (Y i u) ∂uniforms)
      (∫ x, f x ∂(mixture p Y : Measure X)) := by
  rw [mixture_eq hp hs hy] at hi ⊢
  apply (hasSum_integral_measure hi).congr_fun
  intro i
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i),smul_eq_mul,
    integral_map (hy i).aemeasurable hf.aestronglyMeasurable]

theorem observed_integral {p : Perm N → ℝ} (hp : ∀ π, 0 ≤ p π) (hs : ∑ π, p π = 1)
    {f : Observation k → ℝ} (hf : Measurable f) (hi : Integrable f (observed k p)) :
    ∫ x, f x ∂(observed k p : Measure (Observation k)) =
      ∑ π, p π * f (recorded k π) := by
  have h : HasSum p 1 := hs ▸ hasSum_fintype p
  have hu := mixture_integral hp h (Y := fun π _ => recorded k π)
    (fun _ => measurable_const) hf hi
  simpa [observed] using hu.tsum_eq.symm

theorem independent_integral {b : Option ℝ} (hn : ∀ i, 0 ≤ means b k i)
    {f : Observation k → ℝ} (hf : Measurable f) (hi : Integrable f (independent b k)) :
    HasSum (fun m => jointPoisson (means b k) m * PDmean (fun v => f (m,v)))
      (∫ x, f x ∂(independent b k : Measure (Observation k))) :=
  mixture_integral (joint_nn hn) (joint_sum hn) (Y := pairDraw)
    (fun _ => measurable_const.prodMk pd_measurable) hf hi

end Dilute
