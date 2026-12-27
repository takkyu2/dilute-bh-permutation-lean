module

public import Gas.SampleDistance

/-!
# Approximation of bounded Lipschitz tests by a fixed number of tags
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}

variable {p : Law (Perm N)} {f : Masses → ℝ} {C : ℝ}

theorem lipschitz (hf : UnitTest f C) (p : Law (Perm N)) (e : Fin k ↪ Fin N) :
    |(∑ π, p.pm π * f (fractions N (profile π))) -
      ∑ π, f (fractions k (profile (restrictTo e π))) * p.pm π| ≤ C * p.avg (distance e) := by
  rw [← sum_sub_distrib,Law.avg,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun π _ => ?_
  rw [mul_comm (p.pm _),← sub_mul,abs_mul,abs_of_nonneg (p.nn _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf.lip _ _) (p.nn _)

theorem empirical (hf : UnitTest f C) (hp : Central p.pm) (e : Fin k ↪ Fin N)
    (hk : 0 < k) (hn : 0 < N) (hd : 0 < δ) (hu : δ ≤ 1)
    (hv : (δ^2)⁻¹ * (k:ℝ)⁻¹ ≤ δ) (he : tv (deletedLaw p.pm e) (equally k) < δ)
    (ht : dist (E k (fun M => f (fractions k M))) (PDmean f) < δ) :
    dist (∑ π, p.pm π * f (fractions N (profile π))) (PDmean f) ≤ (10*C+3)*δ := by
  have hc := hf.nn
  have hh := (lipschitz hf p e).trans (mul_le_mul_of_nonneg_left (mean_distance hp e hk hn hd hu) hc)
  have hs := compare p.pm e (fun σ => f (fractions k (profile σ)))
    (fun σ => by rw [abs_of_nonneg (hf.lo _)];exact hf.hi _)
  rw [uniform_mean k (fun M => f (fractions k M))] at hs
  rw [Real.dist_eq] at ht ⊢
  refine (abs_sub_le _ (∑ π, f (fractions k (profile (restrictTo e π))) * p.pm π) _).trans ?_
  refine (add_le_add hh (abs_sub_le _ (E k (fun M => f (fractions k M))) _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_left he.le hc,he,hs,ht]

theorem choose_sample (hf : UnitTest f C) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ > (0:ℝ), ∀ {N : ℕ} (p : Law (Perm N)), Central p.pm → k ≤ N →
      (∀ e : Fin k ↪ Fin N, tv (deletedLaw p.pm e) (equally k) < δ) →
      dist (∑ π, p.pm π * f (fractions N (profile π))) (PDmean f) < ε := by
  have hc := hf.nn
  let δ := min 1 (ε/(10*C+4))
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have hu : δ ≤ 1 := min_le_left _ _
  have hx : (10*C+3)*δ < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10*C+4)).mp
      (show δ ≤ ε/(10*C+4) from min_le_right _ _)
    linarith only [hh,hd]
  have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((δ^2)⁻¹)
  rw [mul_zero] at ht
  obtain ⟨k,hk,hv,ht'⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (eventually_lt_nhds hd)).and (Metric.tendsto_nhds.mp hf.uniform_limit δ hd))).exists
  refine ⟨k,hk,δ,hd,?_⟩
  intro N p hp hn ha
  let e : Fin k ↪ Fin N := Fin.castLEEmb hn
  exact lt_of_le_of_lt (empirical hf hp e hk (hk.trans_le hn) hd hu hv.le (ha e) ht') hx

end Sample

end Dilute
