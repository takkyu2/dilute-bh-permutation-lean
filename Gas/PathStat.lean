module

public import Gas.TrialTail

/-!
# Positive linear functionals for single-path estimates
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω]

namespace Stat
variable (E : Stat Ω)
omit [Fintype Ω] in
theorem scale (t : ℝ) (f : Ω → ℝ) : E (fun x => t*f x) = t*E f := map_smul E t f
omit [Fintype Ω] in
theorem times (t : ℝ) (f : Ω → ℝ) : E (fun x => f x*t) = E f*t := by
  simp_rw [mul_comm _ t]
  exact E.scale t f
omit [Fintype Ω] in
theorem sum_apply {ι : Type} (I : Finset ι) (f : ι → Ω → ℝ) :
    E (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, E (f i) := by
  rw [← map_sum]
  congr
  ext
  simp
omit [Fintype Ω] in
theorem zero_le (h : Monotone E) {f : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ E f := le_trans (map_zero E).symm.le (h hf)
end Stat

def weighted {ι : Type} [Fintype ι] (p : ι → ℝ) : Stat ι where
  toFun f := ∑ i, f i*p i
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,RingHom.id_apply]

theorem weighted_mono {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) :
    Monotone (weighted p) :=
  fun _ _ h => sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hp i)

def onePath (S : Segment L Ω) (x y : Site L) := weighted (S.trialPath (fun _ => 1) x y)

theorem onePath_apply (S : Segment L Ω) (x y : Site L) (f : Ω → ℝ) :
    onePath S x y f = S.single f x y := by
  exact sum_congr rfl fun _ _ => by simp [Segment.trialPath,mul_ite]

theorem onePath_mono (S : Segment L Ω) (x y : Site L) : Monotone (onePath S x y) := by
  apply weighted_mono
  intro i
  rw [Segment.trialPath]
  split
  · simpa using S.nonneg i
  exact le_rfl

theorem onePath_support (S : Segment L Ω) (x y : Site L) {f q : Ω → ℝ}
    (hf : ∀ w, S.src w = x → S.dst w = y → f w = q w) :
    onePath S x y f = onePath S x y q := by
  apply sum_congr rfl
  intro w _
  rw [Segment.trialPath]
  split
  next h => rw [hf w h.1.symm h.2.symm]
  simp

def feeMean (S : Segment L Ω) (h : ℝ) (c : Site L) : Stat Ω where
  toFun f := ∑ y, ∑ x, spread h c x * spread h c y * onePath S x y f
  map_add' _ _ := by simp only [map_add,mul_add,sum_add_distrib]
  map_smul' a _ := by
    simp only [map_smul,smul_eq_mul,mul_left_comm _ a,← mul_sum,RingHom.id_apply]

theorem feeMean_apply (S : Segment L Ω) (h : ℝ) (c : Site L) (f : Ω → ℝ) :
    feeMean S h c f = feeMass h c (S.single f) := by
  simp only [feeMean,LinearMap.coe_mk,AddHom.coe_mk,onePath_apply,feeMass]

theorem feeMean_mono (S : Segment L Ω) (h : ℝ) (c : Site L) : Monotone (feeMean S h c) :=
  fun _ _ hf => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (onePath_mono _ _ _ hf)
      (mul_nonneg (spread_pos _ _ _).le (spread_pos _ _ _).le)

end Dilute
