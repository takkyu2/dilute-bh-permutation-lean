module

public import Gas.Winter
public import Gas.B13

/-!
# Convergence to the uniform permutation law at zero temperature, including a tag bound uniform in L
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M n k : ℕ} {g β t G ε : ℝ}
namespace Winter

theorem bounded (G : ℝ) (M k : ℕ) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ {L N : ℕ} {g β : ℝ}, 0 ≤ g → g ≤ G → N ≤ M → j*side L^2 < β →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (law L N g β) e) (equally k) < ε := by
  obtain ⟨c,hc,h⟩ := tagged_mix k
  have hu := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (rate_nn M G) (rate_lt M G)).const_mul 2).const_mul c
  rw [mul_zero,mul_zero] at hu
  obtain ⟨j,hj⟩ := (hu.eventually (eventually_lt_nhds hε)).exists
  refine ⟨j,fun {_ _ _ _} hg hG hm ht e => ?_⟩
  exact lt_of_le_of_lt (h (mul_nonneg zero_le_two (pow_nonneg (rate_nn M G) j))
    (law_sum _ _ _ _) (contraction hg hG hm j ht) e) hj

theorem frozen (L N : ℕ) (hg : 0 ≤ g) :
    Tendsto (fun β => tv (law L N g β) (equally N)) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := finite_mix N
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (rate_nn N g) (rate_lt N g)).const_mul 2).const_mul c
  rw [mul_zero,mul_zero] at hu
  obtain ⟨j,hj⟩ := (hu.eventually (eventually_lt_nhds he)).exists
  filter_upwards [eventually_gt_atTop ((j:ℝ)*side L^2)] with β hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tv_nn _ _)]
  refine lt_of_le_of_lt (h (mul_nonneg zero_le_two (pow_nonneg (rate_nn N g) j))
    (law_sum _ _ _ _) ?_) hj
  intro σ i l hil
  exact (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ σ)).trans
    (contraction hg le_rfl le_rfl j hb ⟨i,l,hil⟩)

end Winter

end Dilute
