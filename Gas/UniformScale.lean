module

public import Gas.Narrow
public import Gas.LongTags

/-!
# The finite two-threshold formulation of the mesoscopic tag theorem
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M k : ℕ} {g β h D R ε : ℝ}

theorem Seed.threshold {P : Seed D → Prop} (he : ∀ᶠ a in asymptotic D, P a) :
    ∃ H R : ℝ, ∃ c > (0:ℝ), ∀ a : Seed D, H ≤ a.h → R ≤ side a.L/a.h →
      Real.log (side a.L) ≤ c*a.loadB → P a := by
  obtain ⟨s,hs,t,ht,hp⟩ := eventually_inf.mp he
  obtain ⟨s₁,h₁,s₂,h₂,hs'⟩ := mem_inf_iff.mp hs
  obtain ⟨u,hu,hu'⟩ := mem_comap.mp h₁
  obtain ⟨v,hv,hv'⟩ := mem_comap.mp h₂
  obtain ⟨w,hw,hw'⟩ := mem_comap.mp ht
  obtain ⟨H,hH⟩ := mem_atTop_sets.mp hu
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hv
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hw
  refine ⟨H,R,b/2,half_pos hb,?_⟩
  intro a ha hr hc
  apply hp
  rw [hs']
  refine ⟨⟨hu' (hH _ ha),hv' (hR _ hr)⟩,hw' (hb' ?_)⟩
  have hg : 0 ≤ Real.log (side a.L) := Real.log_nonneg (by
    unfold side;linarith [Nat.cast_nonneg (α:=ℝ) a.L])
  change dist (Real.log (side a.L)/a.loadB) 0 < b
  rw [Real.dist_eq,sub_zero,Seed.loadB,abs_of_nonneg (div_nonneg hg a.a.bpos.le)]
  exact lt_of_le_of_lt ((div_le_iff₀ a.a.bpos).mpr hc) (half_lt_self hb)

/-- D is a common upper bound on g and h²/β. Neither the population nor ℓ/h
needs to diverge. -/
theorem two_thresholds (hd : 1000000 ≤ D) (k : ℕ) (hε : 0 < ε) :
    ∃ H : ℝ, ∃ c > (0:ℝ), ∀ {L N : ℕ} {g β h : ℝ},
      Parameters L N g β h D → H ≤ h → Real.log (side L) ≤ c*cellMass L N h →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (law L N g β) e) (equally k) < ε := by
  obtain ⟨H,R,c,hc,hb⟩ := Seed.threshold (Seed.long_tags (by linarith : 0 < D) k hε)
  let R' := max R (D^100)
  obtain ⟨B,hs⟩ := narrow_tags D R' k hε
  refine ⟨max B (max H (D^500)),c,hc,?_⟩
  intro L N g β h a hh ht e
  obtain ⟨h1,h2⟩ := max_le_iff.mp hh
  rcases le_total (side L/h) R' with hl|hl
  · exact hs a h1 hl e
  obtain ⟨h3,h4⟩ := max_le_iff.mp hl
  have b : Bulk L N g β h D := ⟨hd,a.gp,a.gb,(max_le_iff.mp h2).2,(le_div_iff₀ a.hp).mp h4,
    a.scale,a.time⟩
  exact hb ⟨L,N,g,β,h,b,a.cap⟩ (max_le_iff.mp h2).1 h3 ht e

end Dilute
