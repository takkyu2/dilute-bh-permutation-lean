module

public import Gas.Bins
public import Gas.PD

/-!
# One step of the discrete to continuous stick comparison
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

def trial (f : Masses → ℝ) (M : Pieces) (k : ℕ) (x : ℝ) (u : Draws) :=
  f (sortMass (M + sticks k x u))

def stickMean (f : Masses → ℝ) (M : Pieces) (k : ℕ) (x : ℝ) :=
  ∫ u, trial f M k x u ∂uniforms

theorem cond_cont {F : Draws → ℝ} (hc : Continuous F) :
    Continuous (fun t : I => ∫ u, F (prepend (t,u)) ∂uniforms) := by
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := uniforms) (f := fun t u => F (prepend (t,u))) (hc.comp prepend_cont) isCompact_univ

theorem draw_compare {F G : Draws → ℝ} {x : ℝ} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ u, |F u - G u| ≤ x) :
    |(∫ u, F u ∂uniforms) - ∫ u, G u ∂uniforms| ≤ x := by
  have h1 := hf.integrable_of_hasCompactSupport (μ := uniforms) (HasCompactSupport.of_compactSpace _)
  have h2 := hg.integrable_of_hasCompactSupport (μ := uniforms) (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (h1.sub h2).abs (integrable_const x) h

variable {f : Masses → ℝ} {C x a : ℝ} {M : Pieces} (hf : UnitTest f C)
include hf

theorem trial_cont (hm : Valid M) (k : ℕ) (hx : 0 ≤ x) : Continuous (trial f M k x) :=
  hf.cont.comp (sticks_cont k hm continuous_const (fun _ => hx) continuous_id)

theorem first_stick (hm : Valid M) (ha : 0 ≤ a) (k : ℕ) {n j : ℕ} (hj : j ≤ n) (t : I)
    (ht : |(j:ℝ) - n*(t:ℝ)| ≤ 1) :
    |stickMean f (j*a ::ₘ M) k ((n-j:ℕ)*a) -
      ∫ u, trial f M (k+1) (n*a) (prepend (t,u)) ∂uniforms| ≤ C * (2*a) := by
  have hj' := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  have ht' := mul_nonneg hn' t.property.1
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n-j)) ha
  have h2 := mul_nonneg hn' (remainder_nonneg t)
  apply draw_compare (trial_cont hf (hm.cons hj') k h1)
    ((trial_cont hf hm (k+1) hn').comp (prepend_cont.comp (continuous_const.prodMk continuous_id)))
  intro u
  apply (hf.lip _ _).trans
  apply mul_le_mul_of_nonneg_left _ hf.nn
  let U := sticks k ((n-j:ℕ)*a) u
  let V := sticks k (n*a*(1-(t:ℝ))) u
  change dist (sortMass ((j*a ::ₘ M) + U))
    (sortMass (M + (n*a*(t:ℝ) ::ₘ V))) ≤ 2*a
  rw [Multiset.add_cons,← Multiset.cons_add]
  refine (dist_triangle _ (sortMass ((j*a ::ₘ M)+V)) _).trans ?_
  have he := dist_sticks k (hm.cons hj') h1 h2 u
  refine (add_le_add he (le_of_eq (by
    rw [Multiset.cons_add,Multiset.cons_add,(hm.add (valid_sticks k h2 u)).dist_cons hj' ht'] :
    dist (sortMass ((j*a ::ₘ M) + V)) (sortMass ((n*a*(t:ℝ) ::ₘ M) + V)) =
      |j*a - n*a*(t:ℝ)|))).trans ?_
  rw [Nat.cast_sub hj,show ((n:ℝ)-j)*a - n*a*(1-(t:ℝ)) = -((j-n*(t:ℝ))*a) by ring,
    show j*a - n*a*(t:ℝ) = (j-n*(t:ℝ))*a by ring,abs_neg,abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_right ht ha]

end Dilute
