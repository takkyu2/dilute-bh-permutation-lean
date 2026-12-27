module

public import Gas.Smoothing

/-!
# The positive part of a violation of relative swap invariance
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def swing (q a b : ℝ) := max 0 (|a-b| - q*(a+b))

namespace swing

variable {q r a b c d : ℝ}

theorem nn (q a b : ℝ) : 0 ≤ swing q a b := le_max_left _ _
theorem base (q a b : ℝ) : |a-b| ≤ q*(a+b) + swing q a b := by
  rw [add_comm,← sub_le_iff_le_add]
  exact le_max_right _ _

theorem symm (q a b : ℝ) : swing q a b = swing q b a := by
  rw [swing,swing,abs_sub_comm,add_comm a]

theorem top (ha : 0 ≤ a) (hb : 0 ≤ b) : |a-b| ≤ a+b := by
  rw [abs_le];constructor <;> linarith

theorem one (ha : 0 ≤ a) (hb : 0 ≤ b) : swing 1 a b = 0 := by
  rw [swing,one_mul,max_eq_left (sub_nonpos.mpr (top ha hb))]

theorem scale (q a b : ℝ) (hc : 0 ≤ c) : swing q (c*a) (c*b) = c * swing q a b := by
  rw [swing,swing,← mul_sub,abs_mul,abs_of_nonneg hc,← mul_add,mul_left_comm q c,← mul_sub,
    mul_max_of_nonneg _ _ hc,mul_zero]

theorem sum {ι : Type} [Fintype ι] (q : ℝ) (f g : ι → ℝ) :
    swing q (∑ i, f i) (∑ i, g i) ≤ ∑ i, swing q (f i) (g i) := by
  refine max_le (sum_nonneg fun _ _ => nn _ _ _) ?_
  rw [← sum_sub_distrib,← sum_add_distrib,mul_sum,sub_le_iff_le_add',← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => base _ _ _)

theorem tensor (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    swing (q*r) (a*c+b*d) (a*d+b*c) ≤
      swing q a b * (c+d) + (a+b) * swing r c d := by
  refine max_le (add_nonneg (mul_nonneg (nn _ _ _) (add_nonneg hc hd))
    (mul_nonneg (add_nonneg ha hb) (nn _ _ _))) ?_
  rw [show a*c+b*d-(a*d+b*c) = (a-b)*(c-d) by ring,abs_mul]
  have h1 := mul_le_mul_of_nonneg_right (base q a b) (abs_nonneg (c-d))
  have h2 := mul_le_mul_of_nonneg_left (base r c d) (mul_nonneg hq (add_nonneg ha hb))
  have h3 := mul_le_mul_of_nonneg_left (top hc hd) (nn q a b)
  have h4 := mul_le_of_le_one_left (mul_nonneg (add_nonneg ha hb) (nn r c d)) hq'
  linarith only [h1,h2,h3,h4]

theorem clipped {A : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a ≤ A*b+c) (h' : b ≤ A*a+d) :
    swing (1-A⁻¹) a b ≤ c+d := by
  have hp := zero_lt_one.trans_le hA
  have hl : a * A⁻¹ ≤ b + c := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp];nlinarith
  have hr : b * A⁻¹ ≤ a + d := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp];nlinarith
  have hi : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  refine max_le (add_nonneg hc hd) ?_
  rw [sub_le_iff_le_add,abs_le]
  constructor <;> linarith only [hl,hr,ha,hb,hc,hd,mul_le_of_le_one_right ha hi,
    mul_le_of_le_one_right hb hi]

end swing

end Dilute
