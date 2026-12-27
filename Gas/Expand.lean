module

public import Gas.Moves
public import Gas.Small

/-!
# Cancellation of the contact against first-order terms
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r C b : ℝ}

def pairTest (g r : ℝ) (x y : Site L) := walk L (r^2) x y / corr g r x y

def leading (g r : ℝ) (X : Config L N) :=
  coupling L g r / 2 * ∑ i, ∑ j ∈ others i, pairTest g r (X i) (X j)

def defectTerm (g r : ℝ) (X : Config L N) (i : Fin N) (e : Dir) :=
  second (others i) (fun j => stepCost g r e (X i) (X j))

theorem linear_pair (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (x y : Site L) :
    g / 2 * sameSite x y - (∑ e, stepCost g r e x y) =
      coupling L g r / 2 * pairTest g r x y := by
  have hp := corr_pos hg hr x y
  have h (e : Dir) : -(stepCost g r e x y) =
      (corr g r x y - corr g r (x+shift L e) y) / corr g r x y := by
    rw [sub_div,div_self hp.ne',stepCost];ring
  rw [sub_eq_add_neg,← sum_neg_distrib]
  simp_rw [h]
  rw [← sum_div,← lap_dir x (fun z => corr g r z y),pairTest]
  field_simp
  linarith only [corr_eq hg r x y]

theorem contact_others (X : Config L N) :
    contact X = (∑ i, ∑ j ∈ others i, sameSite (X i) (X j))/2 := by
  rw [contact]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase _ _ (mem_univ i),ite_eq_left rfl,zero_add]
  exact sum_congr rfl fun j hj => ite_eq_right (others_ne hj).symm

theorem payment_eq (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) :
    payment g r X = leading g r X - ∑ i, ∑ e, defectTerm g r X i e := by
  have h (i : Fin N) (e : Dir) : 1 - factor g r X i e =
      -(∑ j ∈ others i, stepCost g r e (X i) (X j)) - defectTerm g r X i e := by
    rw [factor_eq hg hr,defectTerm,second,above];ring
  rw [payment,contact_others,leading]
  simp only [h,sum_sub_distrib,sum_neg_distrib]
  rw [← add_sub_assoc,← mul_div_assoc,← div_mul_eq_mul_div]
  congr 1
  simp only [mul_sum,← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset Dir)),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [sum_neg_distrib,← sub_eq_add_neg,linear_pair hg hr]

end Dilute
