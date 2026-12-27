module

public import Gas.Window

/-!
# Polarization of the reduced heat kernel in a common eigenspace
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) (g β : ℝ)

def tagEntry (f h : Config L k → ℝ) :=
  ipT e g β (tagFlat L e * mark e f) (tagFlat L e * mark e h)

def meanPair (f h : Config L k → ℝ) := (∑ X, f X * h X) / volume L^k

theorem mean_squares (f h : Config L k → ℝ) :
    meanSq (f-h) = meanSq f + meanSq h - 2*meanPair f h := by
  simp only [meanSq,meanPair,Pi.sub_apply,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    add_div,sub_div]
  ring

theorem mean_difference {f h : Config L k → ℝ} (hf : meanSq f = 1) (hh : meanSq h = 1) :
    meanSq (f-h) ≤ 4 := by
  have ht := sum_le_sum (s := univ) fun X _ => two_sq_bound (f X) (h X)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have h' := div_le_div_of_nonneg_right ht (pow_nonneg (volume_pos L).le k)
  rw [add_div,mul_div_assoc,mul_div_assoc,← meanSq.eq_def f,← meanSq.eq_def h,hf,hh] at h'
  exact h'.trans (by norm_num)

theorem mean_abs {f h : Config L k → ℝ} (hf : meanSq f = 1) (hh : meanSq h = 1) :
    |meanPair f h| ≤ 1 := by
  have ha := meanSq_nn (f-h)
  have hb := mean_difference hf hh
  rw [mean_squares,hf,hh] at ha hb
  rw [abs_le]
  constructor <;> linarith

theorem entry_polar (f h : Config L k → ℝ) :
    tagEntry e g β (f-h) (f-h) = tagEntry e g β f f + tagEntry e g β h h -
      2 * tagEntry e g β f h := by
  have he : mark e (f-h) = mark e f - mark e h := by
    ext X Y
    simp only [mark,diagonal_apply,Pi.sub_apply,Matrix.sub_apply]
    split <;> simp
  simp only [tagEntry,he,Matrix.mul_sub,ipT_sub]
  let A := tagFlat L e * mark e f
  let B := tagFlat L e * mark e h
  rw [ipT_sym e g β (A-B) A,ipT_sym e g β (A-B) B,ipT_sub,ipT_sub,ipT_sym e g β B A]
  ring

theorem entry_abs (f h : Config L k → ℝ) :
    |tagEntry e g β f h| ≤ (tagEntry e g β f f + tagEntry e g β h h)/2 := by
  have he : tagEntry e g β f h ^ 2 ≤ tagEntry e g β f f * tagEntry e g β h h :=
    ipT_cs _ _ _ _ _
  have hf : 0 ≤ tagEntry e g β f f := ipT_nn _ _ _ _
  have hh : 0 ≤ tagEntry e g β h h := ipT_nn _ _ _ _
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (tagEntry e g β f f - tagEntry e g β h h)]

theorem entry_limit (k : ℕ) {D R : ℝ} (hd : 1 ≤ D) (hr : 0 ≤ R) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → 2*D^4 ≤ side L → β ≤ D*side L^2 → n₀ ≤ N →
    ∀ (μ : ℝ) (f h : Config L k → ℝ), 0 ≤ μ → β*μ ≤ R →
    pathGen L k 0 *ᵥ f = μ • f → pathGen L k 0 *ᵥ h = μ • h →
    meanSq f = 1 → meanSq h = 1 →
    |tagEntry e g β f h - weight μ β * meanPair f h| ≤ ε := by
  obtain ⟨n,hn⟩ := one_mode_limit k hd (window_one hd hr k) (half_pos he)
  refine ⟨n,?_⟩
  intro L N g β e a hl hb hN μ f h hm hu hf hh h1 h2
  have ha (v : Config L k → ℝ) (hv : pathGen L k 0 *ᵥ v = μ • v) (hs : meanSq v ≤ 4) :
      |tagEntry e g β v v - weight μ β * meanSq v| ≤ ε/2 :=
    hn e a hl hb hN μ v (window_slow hd a.warm a.time_heat hu hv hm hs)
  have h3 := ha (f-h) (by rw [mulVec_sub,hf,hh,smul_sub]) (mean_difference h1 h2)
  rw [entry_polar,mean_squares] at h3
  rw [abs_le]
  constructor <;> linarith only [he,abs_le.mp h3,abs_le.mp (ha f hf (by linarith)),
    abs_le.mp (ha h hh (by linarith))]

end Dilute
