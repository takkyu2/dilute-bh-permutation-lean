module

public import Gas.Draws

/-!
# Comparison of a discrete uniform draw with a continuous one
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem sum_begin_one (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, f j = ∑ i ∈ range n, f (i+1) := by
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp,sum_Ico_eq_sum_range]
  simp [add_comm 1]

theorem bin_compare {n : ℕ} (hn : 0 < n) (g B : ℕ → ℝ) {F : I → ℝ} (hc : Continuous F)
    (h : ∀ j ∈ Icc 1 n, ∀ t : I, |(j:ℝ)-n*(t:ℝ)| ≤ 1 → |g j - F t| ≤ B j) :
    |(∑ j ∈ Icc 1 n, g j) - n * ∫ t, F t| ≤ ∑ j ∈ Icc 1 n, B j := by
  let f := fun x => F (Set.projIcc 0 1 zero_le_one x)
  let a (i : ℕ) := (i:ℝ) / n
  have hf : Continuous f := hc.comp continuous_projIcc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : ∫ t : I, F t = ∫ x in a 0..a n, f x := by
    have he : F = fun t : I => f t := by
      funext t;unfold f;rw [Set.projIcc_of_mem _ t.property]
    conv_lhs => rw [he]
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      show a 0 = 0 by simp [a],show a n = 1 by exact div_self hn'.ne',
      intervalIntegral.integral_of_le zero_le_one]
  rw [hi,← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),
    sum_begin_one,sum_begin_one,mul_sum,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
  have hin := mem_range.mp hi
  have hj : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast hin
  have hw : a (i+1) - a i = 1 / (n:ℝ) := by simp [a,add_div]
  have hab : a i ≤ a (i+1) := sub_nonneg.mp (by rw [hw];positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i+1))
    (C := B (i+1)) (f := fun x => g (i+1) - f x) (by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h0 : 0 ≤ x := le_trans (by unfold a;positivity) hx.1.le
      have h1 : x ≤ 1 := hx.2.trans ((div_le_one hn').mpr hj)
      rw [Real.norm_eq_abs]
      unfold f
      rw [Set.projIcc_of_mem _ ⟨h0,h1⟩]
      apply h _ (mem_Icc.mpr ⟨by omega,hin⟩)
      change |((i+1:ℕ):ℝ) - n*x| ≤ 1
      have hl := (div_lt_iff₀ hn').mp hx.1
      have hr := (le_div_iff₀ hn').mp hx.2
      rw [abs_le]
      push_cast at hr ⊢
      constructor <;> linarith)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,hw,
    abs_of_pos (show 0 < 1/(n:ℝ) by positivity)] at hI
  have H := mul_le_mul_of_nonneg_left hI hn'.le
  rw [← abs_of_pos hn',← abs_mul,abs_of_pos hn'] at H
  convert H using 2 <;> field_simp

end Dilute
