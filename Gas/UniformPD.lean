module

public import Gas.StickError

/-!
# Uniform permutations converge in law to PD(1), including fixed insertions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
variable {f : Masses → ℝ} {C : ℝ} {V U : Shape}

theorem insertion_dist (hv : V ∈ classes k) (hu : U ∈ classes (N-k)) (h : k < N) :
    dist (fractions N (V+U)) (fractions (N-k) U) ≤ 2*k*(N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : 0 < ((N-k:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N-k)
  have he : (N:ℝ)⁻¹ ≤ ((N-k:ℕ):ℝ)⁻¹ :=
    inv_anti₀ hd (by exact_mod_cast Nat.sub_le N k)
  let a := (N:ℝ)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr hn).le
  have hs : lengths a U ≤ lengths a (V+U) :=
    Multiset.map_le_map (Multiset.le_add_left _ _)
  unfold fractions
  refine (dist_triangle _ (sortMass (lengths a U)) _).trans ?_
  rw [(valid_lengths ha (V+U)).dist_of_le hs,dist_comm (sortMass (lengths a U)),
    dist_ranked_of_le (lengths_scale_le U ha he)]
  simp only [sum_lengths,Multiset.sum_add,(mem_classes.mp hv).2,(mem_classes.mp hu).2,
    Nat.cast_add,mul_inv_cancel₀ hd.ne',a]
  rw [Nat.cast_sub h.le]
  field_simp
  exact le_of_eq (by ring)

namespace UnitTest
variable (hf : UnitTest f C)
include hf

theorem uniform_approx (k : ℕ) (hn : 0 < N) :
    |E N (fun M => f (fractions N M)) - ∫ u, f (gem k u) ∂uniforms| ≤
      C * (1/2:ℝ)^k + (2*C*k)*(N:ℝ)⁻¹ := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := stick_error hf valid_zero (inv_pos.mpr hp).le k N
  simp only [cycleMean,stickMean,trial,zero_add,mul_inv_cancel₀ hp.ne'] at h
  exact h.trans_eq (show cutError C (N:ℝ)⁻¹ k N = _ from by unfold cutError;field_simp)

theorem uniform_limit :
    Tendsto (fun n => E n (fun M => f (fractions n M))) atTop (𝓝 (PDmean f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨k,hk,hg⟩ := ((ht.eventually (eventually_lt_nhds (show 0 < ε/3 by positivity))).and
    (Metric.tendsto_nhds.mp hf.gem_integral (ε/3) (by positivity))).exists
  have hv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*C*k)
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop 0,hv.eventually
    (eventually_lt_nhds (show 0 < ε/3 by positivity))] with n hn hu
  rw [Real.dist_eq] at hg ⊢
  apply (abs_sub_le _ _ _).trans_lt
  exact (add_le_add_left (hf.uniform_approx k hn) _).trans_lt
    (by dsimp at hu hk;linarith only [hu,hk,hg])

theorem inserted_limit (hv : V ∈ classes k) :
    Tendsto (fun n => E (n-k) (fun U => f (fractions n (V+U)))) atTop (𝓝 (PDmean f)) := by
  have h := hf.uniform_limit.comp (tendsto_sub_atTop_nat k)
  have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C*(2*k))
  rw [mul_zero] at ht
  apply h.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [dist_comm,Real.dist_eq]
  apply E_close
  intro U hU
  exact (hf.lip _ _).trans ((mul_le_mul_of_nonneg_left (insertion_dist hv hU hn) hf.nn).trans_eq
    (mul_assoc _ _ _).symm)

end UnitTest

end Dilute
