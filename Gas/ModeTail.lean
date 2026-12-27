module

public import Gas.Reconstruct

/-!
# Summing the high-energy tail without a mode-counting asymptotic
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem scalar_tail {β μ R : ℝ} (ht : R ≤ β*μ) :
    R * weight μ β ≤ 2 * weight μ (β/2) := by
  have hp := weight_pos μ (β/2)
  rw [show β = β/2 + β/2 from (add_halves β).symm,weight_add,add_halves,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [weight,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ht,Real.add_one_le_exp (β/2*μ)]

theorem window_tail {β μ R : ℝ} (hb : 0 ≤ β) (hm : 0 ≤ μ) (ht : β*μ ≤ R) :
    Real.exp (-R) ≤ weight μ (β/2) := by
  have := mul_nonneg hb hm
  rw [weight,Real.exp_le_exp]
  linarith

variable {g β μ R : ℝ} {e : Slots N k} {f h : Config L k → ℝ}

theorem split_tail (hb : 0 ≤ β) (hm : 0 ≤ μ) (hr : 0 < R) (hf : meanSq f = 1)
    (hh : meanSq h = 1)
    (hs : β*μ ≤ R → |tagEntry e g β f h - weight μ β * meanPair f h| ≤
      Real.exp (-R)/R) :
    R * |tagEntry e g β f h - weight μ β * meanPair f h| ≤
      2 * weight μ (β/2) + β/2 * (μ*tagEntry e g β f f + μ*tagEntry e g β h h) := by
  have hf' : 0 ≤ tagEntry e g β f f := ipT_nn _ _ _ _
  have hh' : 0 ≤ tagEntry e g β h h := ipT_nn _ _ _ _
  by_cases ht : β*μ ≤ R
  · have hu := (le_div_iff₀' hr).mp (hs ht)
    have := weight_pos μ (β/2)
    exact (hu.trans (window_tail hb hm ht)).trans (by
      linarith [mul_nonneg (div_nonneg hb zero_le_two) (add_nonneg
        (mul_nonneg hm hf') (mul_nonneg hm hh'))])
  have hw : |weight μ β * meanPair f h| ≤ weight μ β := by
    rw [abs_mul,abs_of_pos (weight_pos _ _)]
    exact mul_le_of_le_one_right (weight_pos _ _).le (mean_abs hf hh)
  have ha := mul_le_mul_of_nonneg_left
    (abs_sub _ _ |>.trans (add_le_add (entry_abs e g β f h) hw)) hr.le
  have hx := mul_le_mul_of_nonneg_right (le_of_not_ge ht) (add_nonneg hf' hh')
  linarith only [ha,hx,scalar_tail (le_of_not_ge ht)]

theorem sum_tail (s : Spectrum L k) (σ : Perm k) (hb : 0 ≤ β) (hr : 0 < R)
    (hs : ∀ i, β*s.E i ≤ R →
      |tagEntry e g β (s.phi i) (s.shiftBy σ i) -
        weight (s.E i) β * meanPair (s.phi i) (s.shiftBy σ i)| ≤ Real.exp (-R)/R) :
    R * |twist e σ (tagT L e g β)/sectorZ L N g β - mass L 0 β σ| ≤
      2 * (∑ i, weight (s.E i) (β/2)) + β*aveT e g β (tagK L e) := by
  rw [← s.tag_sum,← s.free_sum,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ => split_tail hb (s.en_nn i) hr
    (s.phi_norm i) (s.shift_norm σ i) (hs i)).trans_eq ?_
  have h : (∑ i, s.E i * tagEntry e g β (s.phi i) (s.phi i)) = aveT e g β (tagK L e) :=
    s.tag_moment e 1 g β
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,h,s.tag_moment]
  ring

end Dilute
