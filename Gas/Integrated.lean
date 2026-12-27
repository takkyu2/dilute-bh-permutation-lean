module

public import Gas.Spill

/-!
# Uniform integrated threshold including the first and last time slices
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n : ℕ} {C D t : ℝ}

def grid (n : ℕ) (t : ℝ) (f : ℝ → ℝ) := t/2 * ∑ s : MomentPair n, f (instant s*t)

theorem grid_add (n : ℕ) (t : ℝ) (f h : ℝ → ℝ) :
    grid n t (fun x => f x + h x) = grid n t f + grid n t h := by
  simp only [grid,sum_add_distrib,mul_add]

theorem grid_mul (n : ℕ) (t c : ℝ) (f : ℝ → ℝ) :
    grid n t (fun x => c * f x) = c * grid n t f := by
  rw [grid,← mul_sum,mul_left_comm];rfl

theorem grid_const (n : ℕ) (t c : ℝ) : grid n t (fun _ => c) = n*t*c := by
  simp [grid,MomentPair];ring

theorem grid_cut (n : ℕ) (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) :
    grid n t (fun s => if s ≤ r then 1 else 0) ≤ r+t := by
  let f (i : ℕ) : ℝ := if i*t ≤ r then 1 else 0
  let v (i : ℕ) := max (r+t-i*t) 0
  have ha : Antitone f := by
    intro i j h
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) ht.le
    unfold f
    split_ifs <;> linarith
  refine (mul_le_mul_of_nonneg_left (mesh_quadrature (n := n) f ha) (half_pos ht).le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Fin.sum_univ_eq_sum_range,mul_sum]
  have h (i : ℕ) : t*f i ≤ v i - v (i+1) := by
    unfold f v
    rw [Nat.cast_succ,add_mul,one_mul]
    split_ifs with hi
    · rw [max_eq_left (by linarith : 0 ≤ r+t-i*t),
        max_eq_left (by linarith : 0 ≤ r+t-(i*t+t))]
      linarith
    rw [mul_zero,sub_nonneg]
    exact max_le_max (by linarith) le_rfl
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_range_sub' v]
  exact (sub_le_self _ (le_max_right _ _)).trans_eq
    (by simp [v,max_eq_left (add_nonneg hr ht.le)])

def integratedCap (D C : ℝ) (m : ℕ) :=
  C*D*(Real.exp 64 + 2) + 4*((m:ℝ)+5)*(2*D)

namespace Span
variable (a : Span L n t D)
include a

theorem hundred : 100 ≤ side L :=
  le_trans (by norm_num : (100:ℝ) ≤ 2*4096^4) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) a.big 4) zero_le_two).trans a.large)

theorem integrated_peak : grid n t (peak L) ≤ (Real.exp 64+2)*side L^2 := by
  have he (s : ℝ) : peak L s =
      Real.exp 64 + rootBox L * (if s ≤ rootBox L^6 then 1 else 0) := by
    unfold peak;split <;> simp
  rw [funext he,grid_add,grid_const,grid_mul]
  have hr := root_one L
  have h1 := mul_le_mul_of_nonneg_left (grid_cut n a.pos
    (by have := root_pos L;positivity : 0 ≤ rootBox L^6)) (root_pos L).le
  have h2 : rootBox L * (rootBox L^6+t) ≤ 2*side L^2 := by
    rw [← root_four,← pow_mul]
    linarith only [mul_le_mul_of_nonneg_left a.fine (root_pos L).le,
      pow_le_pow_right₀ hr (by decide : 7 ≤ 4*2),
      le_self_pow₀ hr (by decide : (4*2:ℕ) ≠ 0),root_pos L]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right
    (a.short.trans (half_le_self (sq_nonneg _))) (Real.exp_pos 64).le]

theorem integrated_depth : grid n t (fun s => depth L s D) ≤ 2*D := by
  simp only [depth,grid_mul,grid_add,grid_const]
  have hh : grid n t (fun s => walk L s 0 0) ≤ 1 := a.green_bound _ _
  have hs := side_pos L
  have ht : n*t*(1/side L^2) ≤ 1 := by
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    linarith [a.short,sq_nonneg (side L)]
  rw [mul_comm 2 D]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht,hh]) a.dp.le

theorem integrated_threshold (hc : 0 ≤ C) (m : ℕ) :
    grid n t (fun s => threshold L s D C m) ≤ integratedCap D C m := by
  have hp := a.dp
  have hs := side_pos L
  simp only [threshold,show ∀ x : ℝ, C*D*x/side L^2 = C*D/side L^2*x by intro x;ring,
    grid_add,grid_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left a.integrated_peak
      (by positivity : 0 ≤ C*D/side L^2))
    (mul_le_mul_of_nonneg_left a.integrated_depth
      (by positivity : 0 ≤ 4*((m:ℝ)+5)))).trans_eq ?_
  rw [integratedCap]
  field_simp

end Span

end Dilute
