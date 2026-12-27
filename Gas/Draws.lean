module

public import Gas.ClassMean

/-!
# Separating one uniform draw from the infinite product
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

abbrev Draws := ℕ → I

def uniforms : Measure Draws := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))

instance : IsProbabilityMeasure uniforms := by unfold uniforms;infer_instance

def prepend (w : I × Draws) : Draws
  | 0 => w.1
  | i+1 => w.2 i

theorem prepend_cont : Continuous prepend := by
  apply continuous_pi
  intro i
  cases i <;> simp only [prepend] <;> fun_prop

theorem prepend_map : ((volume : Measure I).prod uniforms).map prepend = uniforms := by
  apply Measure.eq_infinitePi
  intro s t ht
  let v := (s.erase 0).image Nat.pred
  have hv (i : ℕ) : i ∈ v ↔ i+1 ∈ s := by
    simp only [v,mem_image,mem_erase]
    constructor
    · rintro ⟨j,⟨h,hj⟩,rfl⟩
      rwa [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)]
    exact fun h => ⟨i+1,⟨by omega,h⟩,rfl⟩
  have he : prepend ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((v : Set ℕ).pi (fun i => t (i+1))) := by
    ext ⟨x,w⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,mem_coe,hv]
    constructor
    · intro h
      refine ⟨?_,fun i hi => h (i+1) hi⟩
      split
      · exact h 0 ‹_›
      exact Set.mem_univ _
    rintro ⟨h0,h⟩ (_|i) hi
    · rw [ite_eq_left hi] at h0
      exact h0
    exact h i hi
  rw [Measure.map_apply prepend_cont.measurable (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)),he,Measure.prod_prod]
  have hv' : v.image Nat.succ = s.erase 0 := by
    ext j
    cases j <;> simp [hv]
  have hp : uniforms ((v : Set ℕ).pi (fun i => t (i+1))) =
      ∏ i ∈ s.erase 0, volume (t i) := by
    rw [uniforms,Measure.infinitePi_pi _ (fun i _ => ht _),← hv',
      prod_image (Function.Injective.injOn Nat.succ_injective)]
  rw [hp]
  split
  · exact mul_prod_erase s (fun i => volume (t i)) ‹_›
  rw [erase_eq_of_notMem ‹_›,measure_univ,one_mul]

theorem head_integral {f : Draws → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂uniforms = ∫ x : I, ∫ u, f (prepend (x,u)) ∂uniforms := by
  conv_lhs => rw [← prepend_map]
  rw [integral_map prepend_cont.measurable.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_prod (f ∘ prepend) ((hf.comp prepend_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

end Dilute
