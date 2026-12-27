module

public import Gas.ProductGap
public import Gas.UniformBound

/-!
# The exact limiting distance from the uniform permutation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {r : Run} {D : ℝ} {b : Option ℝ} {x : ℝ}

namespace Dilution

variable (a : Dilution r D) (h : AsRatio r b)
include a h

theorem uniformSpread_lower (hx : x < productGap b) :
    ∀ᶠ n in atTop, x < uniformSpread (r.N n) (r.F n) := by
  obtain ⟨k,S,hS⟩ := gap_below h hx
  have ht : Tendsto (fun n => separated (r.N n) (r.F n) S) atTop
      (𝓝 (∑ m ∈ S, countGap b k m)) :=
    tendsto_finsetSum S fun m _ => ((a.count_limit h m).sub ((uniform_counts m).comp a.number)).abs
  exact (ht.eventually (eventually_gt_nhds hS)).mono fun n hn =>
    hn.trans_le (separated_le _ _ S)

theorem uniformSpread_upper (hx : productGap b < x) :
    ∀ᶠ n in atTop, uniformSpread (r.N n) (r.F n) < x := by
  let ε := (x-productGap b)/4
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨k,hk⟩ := ((limitExpense_zero D).eventually
    (eventually_lt_nhds (show 0 < ε/4 by positivity))).exists
  have hn : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, jointPoisson (means b k) m)
      atTop (𝓝 1) := joint_sum (h.nn _)
  have hn' : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, jointPoisson (means none k) m)
      atTop (𝓝 1) := joint_sum (refMeans_nn k)
  obtain ⟨S,hS,hS'⟩ := ((hn.eventually (eventually_gt_nhds
    (show 1-ε < 1 by linarith))).and (hn'.eventually
    (eventually_gt_nhds (show 1-ε < 1 by linarith)))).exists
  have h1 := costShort_limit a.norm (a.count_limit h) S
  have h2 := costShort_limit (n := id) (W := fun _ _ => 1)
    (Eventually.of_forall fun _ => E_const _ _) uniform_counts S
  have h3 := (h1.add (h2.comp a.number)).add ((a.expense_limit k).const_mul 4)
  have h4 := h3.eventually (eventually_lt_nhds (b := 4*ε) (by linarith))
  filter_upwards [a.smooth,a.number.eventually (eventually_gt_atTop 0),h4] with n hs hp hu
  obtain ⟨G,hg⟩ := hs
  have hv := full_bound hp hg (constant_smooth hg.one hg.budget_pos _)
    (short_separated hg.nn S (jointPoisson (means b k)) (jointPoisson (means none k)))
  exact hv.trans_lt (by
    have ht := gap_partial h S
    simp only [Function.comp_apply,id,ε,countGap] at ht hu
    linarith only [ht,hu])

theorem uniform_distance :
    Tendsto (fun i => tv (r.distribution i) (equally (r.N i))) atTop (𝓝 (productGap b/2)) := by
  have ht : Tendsto (fun n => uniformSpread (r.N n) (r.F n)) atTop (𝓝 (productGap b)) :=
    tendsto_order.mpr ⟨fun _ => a.uniformSpread_lower h,fun _ => a.uniformSpread_upper h⟩
  refine (ht.div_const 2).congr' ?_
  filter_upwards [a.central] with n hc
  rw [Run.F,hc.uniformSpread,mul_div_cancel_left₀ _ two_ne_zero]

end Dilution

end Dilute
