module

public import Gas.ThermalRun

/-!
# Total variation, uniform distance, and joint convergence allowing zero-temperature terms
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {n : ℕ}

namespace DiffusiveAt

variable {L N : ℕ → ℕ} {g T : ℕ → ℝ}

theorem full (a : DiffusiveAt L N g T) :
    Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (lawAt (L n) (N n) 0 (T n))) atTop (𝓝 0) := by
  obtain ⟨_,hr⟩ := a.regular.parameters
  refine squeeze_zero' (Eventually.of_forall fun n => tv_nn _ _) ?_ hr.full_tv
  filter_upwards [a.supports] with n hn
  by_cases he : T n = 0
  · rw [he,(at_zero _ _ hn.1).2,(at_zero _ _ (le_refl 0)).2]
    exact (show tv (equally (N n)) (equally (N n)) = 0 by simp [tv]).trans_le (tv_nn _ _)
  simp only [Run.distance,Run.distribution,Run.free,approxRun,lawAt,ite_eq_right he,le_refl]

theorem close (a : DiffusiveAt L N g T) {c : ℝ}
    (h : Tendsto (fun n => T n * side (L n)^2) atTop (𝓝 c)) :
    Tendsto (fun n => tv ((approxRun L N g T).distribution n)
      (lawAt (L n) (N n) (g n) (T n))) atTop (𝓝 0) := by
  by_cases he : c = 0
  · have hb := a.scaling h
    rw [ite_eq_left he] at hb
    obtain ⟨_,hr⟩ := a.regular.parameters
    have hu := hr.uniform_distance hb
    rw [gap_infinity,zero_div] at hu
    refine squeeze_zero' (Eventually.of_forall fun n => tv_nn _ _) ?_ hu
    filter_upwards [a.supports] with n hn
    by_cases ht : T n = 0
    · rw [ht,(at_zero _ _ hn.1).2]
      exact le_rfl
    suffices tv ((approxRun L N g T).distribution n) (lawAt (L n) (N n) (g n) (T n)) = 0 from
      this.trans_le (tv_nn _ _)
    simp [Run.distribution,approxRun,lawAt,ht,tv]
  apply tendsto_const_nhds.congr'
  filter_upwards [h.eventually_ne he] with n hn
  have hh : T n ≠ 0 := left_ne_zero_of_mul hn
  simp [Run.distribution,approxRun,lawAt,hh,tv]

theorem test {p q : Perm n → ℝ} (k : ℕ) (f : BoundedContinuousFunction (Observation k) ℝ) :
    dist (∑ π, p π * f (recorded k π)) (∑ π, q π * f (recorded k π)) ≤
      tv p q * (2 * ‖f‖) := by
  rw [Real.dist_eq,← sum_sub_distrib,tv,← mul_assoc,div_mul_cancel₀ _ two_ne_zero,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [← sub_mul,abs_mul,← Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

theorem variation {p q : Perm n → ℝ} (s : Perm n → ℝ) :
    dist (tv p s) (tv q s) ≤ tv p q := by
  rw [Real.dist_eq,tv,tv,tv,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (p π-s π) (q π-s π)

end DiffusiveAt

theorem absolute_results {L N : ℕ → ℕ} {g T : ℕ → ℝ} (a : DiffusiveAt L N g T) :
    Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (lawAt (L n) (N n) 0 (T n))) atTop (𝓝 0) ∧
    ∀ c : ℝ, Tendsto (fun n => T n * side (L n)^2) atTop (𝓝 c) →
      let b := if c = 0 then none else some c⁻¹
      Tendsto (fun n => tv (lawAt (L n) (N n) (g n) (T n)) (equally (N n)))
        atTop (𝓝 (productGap b / 2)) ∧
      ∀ (k : ℕ) (f : BoundedContinuousFunction (Observation k) ℝ),
        Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (recorded k π)) atTop
          (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => f (m,v)))) := by
  refine ⟨a.full,?_⟩
  intro c h
  obtain ⟨_,hr⟩ := a.regular.parameters
  have hb := a.scaling h
  refine ⟨(hr.uniform_distance hb).congr_dist ?_,?_⟩
  · exact squeeze_zero (fun _ => dist_nonneg) (fun _ => DiffusiveAt.variation _) (a.close h)
  intro k f
  apply (hr.F1 hb f).congr_dist
  have ht := (a.close h).mul_const (2 * ‖f‖)
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => DiffusiveAt.test k f) ht

end Dilute
