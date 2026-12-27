module

public import Gas.F1

/-!
# Support of PD(1) and bounded continuous joint convergence
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory

theorem pd_bound (u : Draws) : ‖pd u‖ ≤ 1 := by
  refine le_of_tendsto' (gem_limit u).norm fun k => ?_
  rw [gem,(valid_sticks k zero_le_one u).norm]
  exact sticks_amount k zero_le_one u

theorem coordinate_cont (i : ℕ) : Continuous (fun x : Masses => x i) := by
  suffices h : LipschitzWith 1 (fun x : Masses => x i) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  simpa only [lp.coeFn_sub,Pi.sub_apply] using lp.norm_apply_le_norm one_ne_zero (x-y) i

theorem pd_order (u : Draws) :
    (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i) := by
  have ht (i : ℕ) : Tendsto (fun k => gem k u i) atTop (𝓝 (pd u i)) :=
    ((coordinate_cont i).tendsto _).comp (gem_limit u)
  constructor
  · exact fun i => ge_of_tendsto' (ht i) fun k => by
      rw [gem,sortMass_apply];exact (valid_sticks k zero_le_one u).ranked_nn i
  intro i j h
  refine le_of_tendsto_of_tendsto' (ht j) (ht i) fun k => ?_
  simp only [gem,sortMass_apply]
  have hn := (valid_sticks k zero_le_one u).ranked_nn i
  by_contra! he
  exact lt_irrefl _ ((ranked_gt hn _ i).mpr (h.trans_lt ((ranked_gt hn _ j).mp he)))

theorem fractions_norm {M : Shape} (hm : M ∈ classes N) (hn : 0 < N) :
    ‖fractions N M‖ = 1 := by
  rw [fractions,(valid_lengths (by positivity) _).norm,sum_lengths,(mem_classes.mp hm).2]
  exact mul_inv_cancel₀ (by positivity)

theorem pd_normalized : ∀ᵐ u ∂uniforms, ‖pd u‖ = 1 := by
  let f := fun x : Masses => 1 - min ‖x‖ 1
  have ht : UnitTest f 1 := by
    refine ⟨zero_le_one,fun x => sub_nonneg.mpr (min_le_right _ _),
      fun x => sub_le_self _ (le_min (norm_nonneg _) zero_le_one),?_⟩
    intro x y
    unfold f
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [Real.dist_eq,NNReal.coe_one] using
      (lipschitzWith_one_norm.min_const 1).dist_le_mul x y
  have h : PDmean f = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ht.uniform_limit tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (E_congr (g := fun _ => 0) fun M hm => ?_).trans (E_const n 0)
    simp [f,fractions_norm hm hn]
  have hi : Integrable (fun u => f (pd u)) uniforms :=
    Integrable.of_bound (ht.cont.measurable.comp pd_measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ht.lo _)];exact ht.hi _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => ht.lo _) hi).mp h
  filter_upwards [he] with u hu
  change 1 - min ‖pd u‖ 1 = 0 at hu
  rw [min_eq_left (pd_bound u)] at hu
  exact (sub_eq_zero.mp hu).symm

theorem Dilution.F1 {r : Run} {D : ℝ} {b : Option ℝ} (a : Dilution r D) (h : AsRatio r b)
    (g : BoundedContinuousFunction (Observation k) ℝ) :
    Tendsto (fun n => ∑ π, r.distribution n π * g (recorded k π)) atTop
      (𝓝 (∑' m, jointPoisson (means b k) m * PDmean (fun v => g (m,v)))) := by
  have hs := independent_integral (h.nn k) g.continuous.measurable (g.integrable _)
  rw [hs.tsum_eq]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (a.joint_limit h k) g).congr' ?_
  filter_upwards [a.scale] with n hn
  exact observed_integral (law_nn hn.repulsive hn.warm.le) (law_sum _ _ _ _)
    g.continuous.measurable (g.integrable _)

end Dilute
