module

public import Gas.Sticks

/-!
# Poisson–Dirichlet as the ℓ¹ limit of ranked GEM(1) sticks
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

def gem (k : ℕ) (u : Draws) : Masses := sortMass (sticks k 1 u)

/-- Descending rearrangement of the successive uniform stick fragments. -/
def pd (u : Draws) : Masses := limUnder atTop (fun k => gem k u)

def PDmean (f : Masses → ℝ) := ∫ u, f (pd u) ∂uniforms

theorem gem_cont (k : ℕ) : Continuous (gem k) := by
  unfold gem
  simpa only [zero_add,id_eq] using sticks_cont k valid_zero (continuous_const (y := (1:ℝ)))
    (fun _ => zero_le_one) (continuous_id (X := Draws))

theorem gem_dist {j k : ℕ} (h : j ≤ k) (u : Draws) :
    dist (gem k u) (gem j u) = ‖gem k u‖ - ‖gem j u‖ := by
  unfold gem
  rw [(valid_sticks k zero_le_one u).dist_of_le (sticks_mono 1 u h),
    (valid_sticks k zero_le_one u).norm,(valid_sticks j zero_le_one u).norm]

theorem gem_mono (u : Draws) : Monotone (fun k => ‖gem k u‖) :=
  fun _ _ h => sub_nonneg.mp (by rw [← gem_dist h];exact dist_nonneg)

theorem gem_limit (u : Draws) : Tendsto (fun k => gem k u) atTop (𝓝 (pd u)) := by
  have hb : BddAbove (Set.range fun k => ‖gem k u‖) := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,rfl⟩
    change ‖sortMass (sticks k 1 u)‖ ≤ 1
    rw [(valid_sticks k zero_le_one u).norm]
    exact sticks_amount k zero_le_one u
  have h := tendsto_atTop_ciSup (gem_mono u) hb
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0 (fun i => (⨆ k, ‖gem k u‖) - ‖gem i u‖) ?_
    (by simpa using (tendsto_const_nhds (x := ⨆ k, ‖gem k u‖)).sub h)
  intro n m i hn hm
  rcases le_total n m with h'|h'
  · rw [dist_comm,gem_dist h']
    exact sub_le_sub (le_ciSup hb m) (gem_mono u hn)
  rw [gem_dist h']
  exact sub_le_sub (le_ciSup hb n) (gem_mono u hm)

scoped instance massMeas : MeasurableSpace Masses := borel Masses
scoped instance massBorel : BorelSpace Masses := ⟨rfl⟩

theorem pd_measurable : Measurable pd :=
  measurable_of_tendsto_metrizable (fun i => (gem_cont i).measurable)
    (tendsto_pi_nhds.mpr gem_limit)

structure UnitTest (f : Masses → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1
  lip : ∀ x y, |f x - f y| ≤ C * dist x y

namespace UnitTest

variable {f : Masses → ℝ} {C : ℝ} (hf : UnitTest f C)
include hf

theorem cont : Continuous f := by
  have h : LipschitzWith ⟨C,hf.nn⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq];exact hf.lip x y
  exact h.continuous

theorem gem_integral : Tendsto (fun k => ∫ u, f (gem k u) ∂uniforms) atTop (𝓝 (PDmean f)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (hf.cont.comp (gem_cont k)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (hf.lo _)]
    exact hf.hi _
  exact (hf.cont.tendsto _).comp (gem_limit u)

theorem PDmem : PDmean f ∈ Set.Icc (0:ℝ) 1 := by
  refine isClosed_Icc.mem_of_tendsto hf.gem_integral (Eventually.of_forall fun k => ?_)
  constructor
  · exact integral_nonneg fun _ => hf.lo _
  have h := integral_mono (μ := uniforms)
    ((hf.cont.comp (gem_cont k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (1:ℝ)) (fun u => hf.hi _)
  simpa using h

end UnitTest

end Dilute
