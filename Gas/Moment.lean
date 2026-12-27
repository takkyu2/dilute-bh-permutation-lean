module

public import Gas.Local
public import Gas.Levy

/-!
# Exponential moment of the smoothed density without independence
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {p : Law (Config L N)} {C D g t u M : ℝ}

theorem Local.exponential (a : Local p C) (f : Site L → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (p.avg fun X => Real.exp (∑ i, f (X i))) ≤
    2 * Real.exp (N * (C/volume L * ∑ y, (Real.exp (f y)-1))) := by
  let h (_i : Fin N) (y : Site L) := Real.exp (f y)-1
  have hh (i y) : 0 ≤ h i y := sub_nonneg.mpr (Real.one_le_exp (hf _))
  have he (X : Config L N) : Real.exp (∑ i, f (X i)) =
      ∑ I ∈ (univ : Finset (Fin N)).powerset, ∏ i ∈ I, h i (X i) := by
    rw [Real.exp_sum,← prod_one_add]
    exact prod_congr rfl fun _ _ => by unfold h; ring
  simp_rw [he]
  rw [Law.sum]
  refine (sum_le_sum fun I _ => a.bound I h hh).trans ?_
  rw [← mul_sum,← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [show (N:ℝ) * (C/volume L * ∑ y, (Real.exp (f y)-1)) =
      ∑ i : Fin N, (C/volume L * ∑ y, h i y) by simp [h],Real.exp_sum]
  have hc := zero_le_one.trans a.one
  have hv := volume_pos L
  exact prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
    (mul_nonneg (by positivity) (sum_nonneg fun y _ => hh i y))) fun i _ =>
      (add_comm _ _).le.trans (Real.add_one_le_exp _)

def cloud (g t : ℝ) (x : Site L) (X : Config L N) := g * ∑ i, walk L t x (X i)

theorem exp_linear {x : ℝ} (hx : 0 ≤ x) (hm : Real.exp x ≤ M) :
    Real.exp x - 1 ≤ x * M := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_left hm hx]

theorem Local.cloud_mgf (a : Local p C) (x : Site L) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (hm : Real.exp (u*g*walk L t x x) ≤ M)
    (hd : g*N ≤ D*side L) :
    (p.avg fun X => Real.exp (u * cloud g t x X)) ≤
      2 * Real.exp (u * (C*D*M/side L^2)) := by
  let f := fun y => u*g*walk L t x y
  have hn (y) : 0 ≤ f y := mul_nonneg (mul_nonneg hu hg) (walk_nonneg ht _ _)
  have h0 : 0 ≤ M := (Real.exp_pos _).le.trans hm
  have hc := zero_le_one.trans a.one
  have hs := side_pos L
  have hv := volume_pos L
  have he : ∑ y, (Real.exp (f y)-1) ≤ u*g*M := by
    refine (sum_le_sum fun y _ => exp_linear (hn y) ((Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (walk_top t x y) (mul_nonneg hu hg))).trans hm)).trans_eq ?_
    simp only [f,← sum_mul,← mul_sum,walk_row,mul_one]
  have hw (X : Config L N) : u * cloud g t x X = ∑ i, f (X i) := by
    rw [cloud,← mul_assoc,mul_sum]
  simp_rw [hw]
  refine (a.exponential f hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (div_nonneg hc hv.le)) (Nat.cast_nonneg N)).trans ?_
  rw [vol]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd
    (show 0 ≤ C*u*M by positivity)]

end Dilute
