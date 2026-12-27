module

public import Gas.FiniteChange

/-!
# Asymptotic independence for each atom of the short counts
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {r : Run} {D C : ℝ} {b : Option ℝ} {f : Masses → ℝ}

def Run.mixed (r : Run) (n : ℕ) (m : Counts k) (f : Masses → ℝ) :=
  ∑ π, r.distribution n π * (point m (counts k (profile π)) * f (fractions (r.N n) (profile π)))

theorem UnitTest.centered_bound (hf : UnitTest f C) (m : Counts k) (n : ℕ) (M : Shape) :
    |point m (counts k M) * (f (fractions n M) - PDmean f)| ≤ 1 := by
  rw [point_eq]
  split
  · rw [one_mul,abs_le]
    constructor <;> linarith only [hf.lo (fractions n M),hf.hi (fractions n M),
      hf.PDmem.1,hf.PDmem.2]
  simp

namespace Dilution
variable (a : Dilution r D) (h : AsRatio r b)
include a

theorem centered (h : AsRatio r b) (m : Counts k) (hf : UnitTest f C) :
    Tendsto (fun n => E (r.N n) (fun M =>
      r.F n M * (point m (counts k M) * (f (fractions (r.N n) M) - PDmean f))))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨K,hk,S,hS⟩ := a.finite_change h k (half_pos he)
  have ht := (hf.weighted_centered hk m (jointPoisson (means b K)) S).comp a.number
  filter_upwards [hS,Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with n hn hm
  simp only [Function.comp_apply,Real.dist_eq,sub_zero] at hm ⊢
  have h1 := (test_change (hf.centered_bound m (r.N n))).trans_lt hn
  linarith only [h1,hm,abs_sub_abs_le_abs_sub
    (E (r.N n) (fun M => r.F n M * (point m (counts k M) * (f (fractions (r.N n) M) - PDmean f))))
    (E (r.N n) (fun M => reweight (jointPoisson (means b K)) S M *
      (point m (counts k M) * (f (fractions (r.N n) M) - PDmean f))))]

theorem mixed_limit (h : AsRatio r b) (m : Counts k) (hf : UnitTest f C) :
    Tendsto (fun n => r.mixed n m f) atTop (𝓝 (jointPoisson (means b k) m * PDmean f)) := by
  have hh := (a.centered h m hf).add ((a.count_limit h m).mul_const (PDmean f))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [a.central] with n hc
  rw [Run.mixed,← hc.expectation (fun M => point m (counts k M) * f (fractions (r.N n) M)),
    countMass,mul_comm _ (PDmean f),← E_scale,← E_add]
  refine E_congr fun M _ => ?_
  unfold Run.F;ring

end Dilution

end Dilute
