module

public import Gas.UniformJoint
public import Gas.ShortTest

/-!
# Finite change of the law of short cycles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {K : ℕ} {q : Counts K → ℝ} {S : Finset (Counts K)}

def changeWeight (q : Counts K → ℝ) (m : Counts K) :=
  q m / jointPoisson (means none K) m

def reweight (q : Counts K → ℝ) (S : Finset (Counts K)) (M : Shape) :=
  if counts K M ∈ S then changeWeight q (counts K M) else 0

theorem reference_pos (m : Counts K) : 0 < jointPoisson (means none K) m := by
  apply prod_pos
  intro i _
  have := length_pos i
  simp only [poisson,powers,means,intensityAt,modeLimit]
  positivity

theorem reweight_nn (hq : ∀ m, 0 ≤ q m) (S : Finset (Counts K)) (M : Shape) :
    0 ≤ reweight q S M := by
  unfold reweight changeWeight
  split
  · exact div_nonneg (hq _) (reference_pos _).le
  exact le_rfl

theorem counts_short (K : ℕ) (M : Shape) : counts K (short K M) = counts K M := by
  funext i
  simp [counts,short,length_le i]

theorem reweight_short (M : Shape) : reweight q S (short K M) = reweight q S M := by
  simp [reweight,counts_short]

theorem reweight_factor (q : Counts K → ℝ) (m : Counts K) :
    Tendsto (fun n => changeWeight q m * countMass n (fun _ => 1) m)
      atTop (𝓝 (q m)) := by
  simpa only [changeWeight,div_mul_cancel₀ _ (reference_pos m).ne'] using
    (uniform_counts m).const_mul (changeWeight q m)

theorem reweight_point {m : Counts K} (hm : m ∈ S) :
    Tendsto (fun n => countMass n (reweight q S) m) atTop (𝓝 (q m)) := by
  refine (reweight_factor q m).congr fun n => ?_
  rw [countMass_point,countMass_point,← E_scale]
  refine E_congr fun M _ => ?_
  by_cases h : counts K M = m <;> simp [reweight,h,hm]

theorem reweight_sum (q : Counts K → ℝ) (S : Finset (Counts K)) :
    Tendsto (fun n => E n (reweight q S)) atTop (𝓝 (∑ m ∈ S, q m)) := by
  refine (tendsto_finsetSum S fun m _ => reweight_factor q m).congr fun n => ?_
  rw [countMass_sum]
  simp only [mul_one]
  rfl

theorem reweight_cost (q : Counts K → ℝ) (S : Finset (Counts K)) :
    Tendsto (fun n => costShort n (reweight q S) S q) atTop (𝓝 0) := by
  have h := tendsto_finsetSum S fun m hm => reweight_point (q := q) hm
  have ht := tendsto_finsetSum S fun m hm => ((reweight_point (q := q) hm).sub_const (q m)).abs
  simpa only [costShort,sub_self,abs_zero,sum_const_zero,add_zero] using
    ((reweight_sum q S).sub h).add ht

theorem subCounts (hk : k ≤ K) (M : Shape) :
    counts k M = fun i => counts K M (Fin.castLE hk i) := rfl

theorem weighted_function (hk : k ≤ K) (m : Counts k) (q : Counts K → ℝ) (S : Finset (Counts K))
    (n : ℕ) (g : Shape → ℝ) :
    E n (fun M => reweight q S M * (point m (counts k M) * g M)) =
      ∑ x ∈ S, (changeWeight q x * point m (fun i => x (Fin.castLE hk i))) * countMass n g x := by
  rw [countMass_sum]
  refine E_congr fun M _ => ?_
  rw [subCounts hk,reweight]
  split <;> simp [mul_assoc]

theorem UnitTest.weighted_centered {C : ℝ} {f : Masses → ℝ} (hf : UnitTest f C) (hk : k ≤ K)
    (m : Counts k) (q : Counts K → ℝ) (S : Finset (Counts K)) :
    Tendsto (fun n => E n (fun M =>
      reweight q S M * (point m (counts k M) * (f (fractions n M) - PDmean f))))
        atTop (𝓝 0) := by
  have h := tendsto_finsetSum S fun x _ => (hf.uniform_centered x).const_mul
    (changeWeight q x * point m (fun i => x (Fin.castLE hk i)))
  simp only [mul_zero,sum_const_zero] at h
  exact h.congr fun n => (weighted_function hk m q S n _).symm

end Dilute
