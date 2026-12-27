module

public import Gas.JointMeasure

/-!
# Finite truncations of observables of counts and masses
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
variable {r : Run} {n : ℕ}

theorem mixed_truncate (r : Run) (n : ℕ) (S : Finset (Counts k)) (g : Observation k → ℝ) :
    (∑ m ∈ S, r.mixed n m (fun v => g (m,v))) =
      ∑ π, r.distribution n π *
        (if counts k (profile π) ∈ S then g (recorded k π) else 0) := by
  unfold Run.mixed
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_sum]
  simp only [point_eq,ite_mul,one_mul,zero_mul,sum_ite_eq,recorded]

theorem mixed_truncate_error (hp : ∀ π, 0 ≤ r.distribution n π)
    (S : Finset (Counts k)) {g : Observation k → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    |(∑ π, r.distribution n π * g (recorded k π)) -
      ∑ m ∈ S, r.mixed n m (fun v => g (m,v))| ≤ 1 - ∑ m ∈ S, r.mixed n m (fun _ => 1) := by
  have hs : (∑ π, r.distribution n π) = 1 := law_sum _ _ _ _
  rw [mixed_truncate r n S g,mixed_truncate r n S (fun _ => 1),← hs,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  split
  · simp [hs]
  rw [mul_zero,sub_zero,sub_zero,abs_of_nonneg (mul_nonneg (hp _) (hg _).1)]
  exact mul_le_of_le_one_right (hp _) (hg _).2

theorem Dilution.truncated_norm {D : ℝ} {b : Option ℝ}
    (a : Dilution r D) (h : AsRatio r b) (S : Finset (Counts k)) :
    Tendsto (fun n => 1 - ∑ m ∈ S, r.mixed n m (fun _ => 1)) atTop
      (𝓝 (1 - ∑ m ∈ S, jointPoisson (means b k) m)) := by
  have hu : UnitTest (fun _ => 1) 0 := ⟨le_rfl,fun _ => zero_le_one,fun _ => le_rfl,by simp⟩
  simpa [PDmean] using (tendsto_finsetSum S fun m _ => a.mixed_limit h m hu).const_sub 1

end Dilute
