module

public import Gas.Expense

/-!
# Full named total variation at and below the diffusion temperature
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {r : Run} {D : ℝ} {b : Option ℝ}

def Run.distance (r : Run) (i : ℕ) := tv (r.distribution i) (r.free.distribution i)

theorem tv_nn (p q : Perm N → ℝ) : 0 ≤ tv p q := by
  unfold tv;exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

namespace Dilution
variable (a : Dilution r D)
include a

theorem fixed_ratio_tv (h : AsRatio r b) : Tendsto r.distance atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨K,hK⟩ := ((limitExpense_zero D).eventually
    (eventually_lt_nhds (show 0 < ε/4 by positivity))).exists
  filter_upwards [a.smooth,a.ideal.smooth,a.short_bound h K he,a.central,a.ideal.central,
    a.number.eventually (eventually_gt_atTop 0),
    (a.expense_limit K).eventually (eventually_lt_nhds hK)]
    with i hi hi' hs hc hc' hn hδ
  obtain ⟨G,hg⟩ := hi
  obtain ⟨G',hg'⟩ := hi'
  have hz : E (r.N i) (fun M => |r.F i M - r.free.F i M|) = 2*r.distance i :=
    hc.distance hc'
  have hu := full_bound hn hg hg' hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ r.distance i from tv_nn _ _)]
  rw [hz] at hu
  linarith only [hu,hδ]

theorem ratio_subseq :
    ∃ (u : ℕ → ℕ) (b : Option ℝ), Tendsto u atTop atTop ∧ AsRatio (r.take u) b := by
  let x (n : ℕ) := (r.ratio n)⁻¹
  have hp : ∀ᶠ n in atTop, 0 < x n ∧ x n ≤ D := by
    filter_upwards [a.scale] with n h
    have := side_pos (r.L n)
    have hb := h.warm
    unfold x Run.ratio
    rw [inv_div]
    exact ⟨by positivity,(div_le_iff₀ hb).mpr h.time⟩
  have ht : ∀ᶠ n in atTop, x n ∈ Set.Icc 0 D := hp.mono fun _ h => ⟨h.1.le,h.2⟩
  obtain ⟨c,hc,u,hu,hl⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  refine ⟨u,?_⟩
  rcases eq_or_lt_of_le hc.1 with h|h
  · subst c
    refine ⟨none,hu.tendsto_atTop,?_⟩
    have he : Tendsto (x ∘ u) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl,hu.tendsto_atTop.eventually (hp.mono fun _ h => h.1)⟩
    change Tendsto (r.ratio ∘ u) atTop atTop
    exact (tendsto_inv_nhdsGT_zero.comp he).congr (fun i => inv_inv _)
  exact ⟨some c⁻¹,hu.tendsto_atTop,inv_pos.mpr h,(hl.inv₀ h.ne').congr fun i => inv_inv _⟩

/-- All N names, with arbitrary oscillations of the inverse diffusion ratio. -/
theorem full_tv : Tendsto r.distance atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose v hv hd using h
  have hv' : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  obtain ⟨u,b,hu,hb⟩ := (a.subseq hv').ratio_subseq
  have ht := ((a.subseq hv').subseq hu).fixed_ratio_tv hb
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
  exact (hd (u i)).not_gt hi

end Dilution

end Dilute
