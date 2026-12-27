module

public import Gas.Spatial

/-!
# Upper and lower bounds at the natural spatial scale
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {R t : ℝ}

theorem heat_peak (L : ℕ) (hr : 0 < R) (hl : R ≤ side L) (ht : R^2 ≤ t) (x y : Site L) :
    walk L t x y ≤ 5/R^3 := by
  have hv : R^3 ≤ volume L := by
    rw [vol]; exact pow_le_pow_left₀ hr.le hl _
  have he : walk L t x y ≤ walk L t x x := by
    apply le_of_mul_le_mul_left _ (volume_pos L)
    linarith only [(abs_le.mp (walk_dev t x y)).2,walk_diag t x]
  apply he.trans
  apply (walk_return x hr ht).trans
  have hi := one_div_le_one_div_of_le (pow_pos hr 3) hv
  exact (add_le_add hi (le_refl _)).trans (by rw [← add_div];exact div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem heat_bulk (hr : 1 ≤ R) (ht : 0 ≤ t) (hl : t ≤ R^2) (x : Site L) :
    1/2 ≤ ∑ y with separation x y ≤ 4*R, walk L t x y := by
  have hp : 0 < R := by linarith
  have he (y : Site L) :
      16*R^2*walk L t x y ≤
        (if separation x y ≤ 4*R then 16*R^2*walk L t x y else 0) +
        walk L t x y*separation x y^2 := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (walk_nonneg ht _ _) (sq_nonneg _))
    next h =>
      rw [zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [lt_of_not_ge h,hp]) (walk_nonneg ht _ _)
  have hh := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_add_distrib,← sum_filter,← mul_sum,walk_row,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hh,walk_msd ht x,hl,sq_nonneg R]

theorem heat_square (hr : 1 ≤ R) (ht : 0 ≤ t) (hl : t ≤ R^2) (x : Site L) :
    1/(10000*R^3) ≤ weightSize (walk L t x) := by
  have hp : 0 < R := by linarith
  let S := univ.filter fun y => separation x y ≤ 4*R
  have hu : (#S:ℝ) ≤ 1728*R^3 :=
    (spatial_card x (by linarith only [hr] : 1 ≤ 4*R)).trans_eq (by ring)
  have he : (∑ y ∈ S, walk L t x y)^2 ≤ (#S:ℝ)*∑ y ∈ S, walk L t x y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun y => walk L t x y)
  have hh : ∑ y ∈ S, walk L t x y ^ 2 ≤ weightSize (walk L t x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hx := he.trans (mul_le_mul hu hh (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  linarith only [hx,pow_le_pow_left₀ (by norm_num) (heat_bulk hr ht hl x) 2]

end Dilute
