module

public import Gas.Truncated
public import Gas.Portmanteau

/-!
# Joint weak convergence with the ℓ¹ topology
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
variable {r : Run} {D : ℝ} {b : Option ℝ}

/-- Joint convergence in the topology of probability measures, including b = ∞ (none). -/
theorem Dilution.joint_limit (a : Dilution r D) (h : AsRatio r b) (k : ℕ) :
    Tendsto (fun n => observed k (r.distribution n)) atTop (𝓝 (independent b k)) := by
  apply unit_criterion
  intro g C hc hg hn hl
  have ht (m : Counts k) : UnitTest (fun v => g (m,v)) C := by
    refine ⟨hn,fun _ => (hg _).1,fun _ => (hg _).2,fun x y => ?_⟩
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hl (m,x) (m,y)
  let q := jointPoisson (means b k)
  let p (m : Counts k) := q m * PDmean (fun v => g (m,v))
  let J := ∫ x, g x ∂(independent b k : Measure (Observation k))
  have hs : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, p m) atTop (𝓝 J) :=
    independent_integral (h.nn _) hc.measurable (int_unit hc hg _)
  have hq : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, q m) atTop (𝓝 1) :=
    joint_sum (h.nn _)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,hS,hS'⟩ := ((Metric.tendsto_nhds.mp hs (ε/3) (by positivity)).and
    (hq.eventually (eventually_gt_nhds (show 1-ε/3 < 1 by linarith)))).exists
  have hu : 1 - ∑ m ∈ S, q m < ε/3 := by linarith
  have hv := tendsto_finsetSum S fun m _ => a.mixed_limit h m (ht m)
  filter_upwards [a.scale,Metric.tendsto_nhds.mp hv (ε/3) (by positivity),
    (a.truncated_norm h S).eventually (eventually_lt_nhds hu)] with n hr hv' ha
  have hp : ∀ π, 0 ≤ r.distribution n π := law_nn hr.repulsive hr.warm.le
  rw [observed_integral hp (law_sum _ _ _ _) hc.measurable (int_unit hc hg _)]
  have hx := (mixed_truncate_error hp S hg).trans_lt ha
  rw [← Real.dist_eq] at hx
  have hw := (dist_triangle _ _ _).trans (add_le_add hv'.le hS.le)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le hx hw).trans_eq (by ring))

end Dilute
