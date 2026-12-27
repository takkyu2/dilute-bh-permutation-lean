module

public import Gas.WeightedDebt

/-!
# Approximation in total variation by a finite change of short-cycle probabilities
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {K : ℕ} {D ε : ℝ} {r : Run} {b : Option ℝ}

theorem small_cost (D : ℝ) (k : ℕ) (he : 0 < ε) : ∃ K ≥ k,
    limitExpense D K + 16*slopeConst D*(perCycle K*2) < ε/4 := by
  have h := (limitExpense_zero D).add ((per_limit.mul_const 2).const_mul (16*slopeConst D))
  rw [zero_mul,mul_zero,zero_add] at h
  exact ((eventually_ge_atTop k).and
    (h.eventually (eventually_lt_nhds (show 0 < ε/4 by positivity)))).exists

theorem Dilution.finite_change (a : Dilution r D) (h : AsRatio r b) (k : ℕ) (he : 0 < ε) :
    ∃ K ≥ k, ∃ S : Finset (Counts K), ∀ᶠ i in atTop,
      E (r.N i) (fun M => |r.F i M - reweight (jointPoisson (means b K)) S M|) < ε := by
  obtain ⟨K,hk,hK⟩ := small_cost D k he
  let q := jointPoisson (means b K)
  have ht : Tendsto (fun S : Finset (Counts K) => ∑ m ∈ S, q m) atTop (𝓝 1) :=
    joint_sum (h.nn K)
  obtain ⟨S,hS,hS'⟩ := ((ht.eventually (eventually_gt_nhds
    (show 1-ε/2 < 1 by linarith))).and
    (ht.eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)))).exists
  refine ⟨K,hk,S,?_⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((reweight_sum q S).eventually
    (eventually_lt_nhds hS'))
  have hc := (costShort_limit a.norm (a.count_limit h) S).add ((reweight_cost q S).comp a.number)
  have hh : (1 - ∑ m ∈ S, q m) + 0 < ε/2 := by linarith
  have hv := (a.expense_limit K).add (((a.n_limit.const_div_atTop 8).const_add
    (perCycle K*2)).const_mul (16*slopeConst D))
  rw [add_zero] at hv
  filter_upwards [a.smooth,a.number.eventually (eventually_gt_atTop 0),
    a.number.eventually (eventually_ge_atTop (B+B)),hc.eventually (eventually_lt_nhds hh),
    hv.eventually (eventually_lt_nhds hK)] with i hi hn hb h1 h2
  obtain ⟨G,hg⟩ := hi
  have hq : ∀ m, 0 ≤ q m := joint_nn (h.nn _)
  have hu := weighted_lift hg hq hn hb (fun n hn => (hB n hn).le)
    (costShort_compare hg.nn (reweight_nn hq S) h1.le)
  exact hu.trans_lt (by linarith only [h2])

theorem test_change {n : ℕ} {F P f : Shape → ℝ} (h : ∀ M, |f M| ≤ 1) :
    |E n (fun M => F M * f M) - E n (fun M => P M * f M)| ≤ E n (fun M => |F M - P M|) := by
  rw [← E_sub]
  refine (E_abs _ _).trans (E_mono fun M _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h _)

end Dilute
