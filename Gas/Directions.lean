module

public import Gas.Scatter

/-!
# Directed nearest-neighbor steps and ratios of pair factors
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

abbrev Dir := Axis × Bool

def shift (L : ℕ) (e : Dir) := if e.2 then step L e.1 else -step L e.1

def reverse : Equiv.Perm Dir where
  toFun e := (e.1,!e.2)
  invFun e := (e.1,!e.2)
  left_inv e := by simp
  right_inv e := by simp

@[simp] theorem shift_reverse (L : ℕ) (e : Dir) : shift L (reverse e) = -shift L e := by
  rcases e with ⟨i,_|_⟩ <;> simp [shift,reverse]

@[simp] theorem dir_size : Fintype.card Dir = 6 := by
  simp [Dir,Axis]

theorem lap_dir (x : Site L) (f : Site L → ℝ) :
    (lap L *ᵥ f) x = ∑ e : Dir, (f x - f (x + shift L e)) := by
  rw [lap_vec,sum_sub_distrib,sum_const,card_univ,dir_size,nsmul_eq_mul,Nat.cast_ofNat,
    Fintype.sum_prod_type]
  simp [shift,sub_eq_add_neg]

variable {g r : ℝ}

theorem grad_dir (hr : 0 ≤ r) (x : Site L) (e : Dir) :
    ∑ y, |potWalk (r^2) (x+shift L e) y - potWalk (r^2) x y| ≤ 8*r := by
  rcases e with ⟨i,_|_⟩
  · simpa [shift,sub_eq_add_neg] using potWalk_grad hr (x-step L i) i
  simp only [shift,ite_true]
  simpa only [abs_sub_comm] using potWalk_grad hr x i

def stepCost (g r : ℝ) (e : Dir) (x y : Site L) :=
  corr g r (x + shift L e) y / corr g r x y - 1

theorem step_sum (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2) (e : Dir) (x : Site L) :
    ∑ y, |stepCost g r e x y| ≤ (1+g)*g*(4*r) := by
  have h (y : Site L) : |stepCost g r e x y| ≤
      (1+g) * (g/2 * |potWalk (r^2) (x+shift L e) y - potWalk (r^2) x y|) := by
    have hp := corr_pos hg hu x y
    rw [stepCost,div_sub_one hp.ne',abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (corr_floor hg hu x y)).trans ?_
    have he : corr g r (x+shift L e) y - corr g r x y = -(coupling L g r/2) *
        (potWalk (r^2) (x+shift L e) y - potWalk (r^2) x y) := by unfold corr;ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg (div_nonneg (coupling_pos _ hg _) zero_le_two),
      div_div_eq_mul_div,div_one,mul_comm _ (1+g)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (coupling_le _ hg r) zero_le_two) (abs_nonneg _)) (by positivity)
  refine (sum_le_sum (fun _ _ => h _)).trans ?_
  simp only [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (grad_dir hr x e) (by positivity)) (by positivity)).trans_eq (by ring)

end Dilute
