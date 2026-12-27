module

public import Gas.Pinning

/-!
# Uniform thermal approximation on every fixed free energy window
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β C D μ R δ : ℝ} {e : Slots N k} {f : Config L k → ℝ}

theorem Accuracy.one_mode (a : Accuracy e g β C R δ f)
    (hf : Slow β C μ f)
    (h1 : sqT e g β (residual g β μ (mark e f))ᵀ ≤ R)
    (h2 : sqT e g β ((residual g β μ (mark e f))ᵀ * mark e f) ≤ R)
    (hb : 0 ≤ β) :
    |sqT e g β (tagFlat L e * mark e f) - weight μ β * meanSq f| ≤ 6*R^2*δ := by
  have h := (weight_pos μ β).le
  have hw : weight μ β ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hf.nn)
  have hh := mul_le_mul hw a.swap_right (abs_nonneg _) zero_le_one
  rw [← abs_of_nonneg h,← abs_mul,abs_le] at hh
  have hp : R ≤ R^2 := by nlinarith [a.r1]
  rw [abs_le]
  constructor <;> linarith only [hh,abs_le.mp a.swap_left,
    abs_le.mp (a.balance hf h1 h2 hb),mul_le_mul_of_nonneg_right hp a.pos]

theorem one_mode_limit (k : ℕ) (hd : 1 ≤ D) (hc : 1 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → 2*D^4 ≤ side L → β ≤ D*side L^2 → n₀ ≤ N →
    ∀ (μ : ℝ) (f : Config L k → ℝ), Slow β C μ f →
    |sqT e g β (tagFlat L e * mark e f) - weight μ β * meanSq f| ≤ ε := by
  let R := max C (max (tagCost D k) (endCost D C k))
  have hc' : C ≤ R := le_max_left _ _
  have hr : 0 < R := zero_lt_one.trans_le (hc.trans hc')
  have ht : tagCost D k ≤ R := le_max_of_le_right (le_max_left _ _)
  have hu : endCost D C k ≤ R := le_max_of_le_right (le_max_right _ _)
  let δ := ε/(6*R^2)
  have hp : 0 < δ := by unfold δ;positivity
  obtain ⟨n,hn⟩ := selection_limit k hd C (sq_pos_of_pos hp)
  refine ⟨n,?_⟩
  intro L N g β e a hl hb hN μ f hf
  have hs := hn e a hl hb hN
  have h0 := hs (fun _ => 1) (by simpa using hc)
  rw [mark_one,Matrix.mul_one] at h0
  have h : Accuracy e g β C R δ f := by
    refine ⟨hc,hc',hp.le,(a.unit_trace e hl hb).trans ht,hf.size,h0,hs f ?_⟩
    intro U
    apply (sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans hc)).mp
    rw [sq_abs]
    exact (hf.size U).trans (by nlinarith)
  refine (h.one_mode hf ((a.end_plain e hl hb hc hf).trans hu)
    ((a.end_cost e hl hb hf hf.toGentle).trans hu) a.warm.le).trans_eq ?_
  unfold δ
  field_simp

end Dilute
