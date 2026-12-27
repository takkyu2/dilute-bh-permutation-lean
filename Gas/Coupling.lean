module

public import Gas.Cut

/-!
# Equal-time control of cross-time occupations
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

def cross (s : ℝ) (X Y : Config L N) := ∑ i, ∑ j, walk L s (X i) (Y j)
def selfPair (s : ℝ) (X : Config L N) := cross s X X

theorem factor_cross (s : ℝ) (X Y : Config L N) :
    cross s X Y = ∑ z, (∑ i, walk L (s/2) (X i) z) * (∑ j, walk L (s/2) (Y j) z) := by
  have he (x y : Site L) : walk L s x y = ∑ z, walk L (s/2) x z * walk L (s/2) y z := by
    conv_lhs => rw [← add_halves s,walk_add, Matrix.mul_apply]
    exact sum_congr rfl fun z _ => congrArg _ (walk_symm _ z y)
  simp only [cross,he,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := (univ : Finset (Fin N))) (f := fun z i =>
    ∑ j, walk L (s/2) (X i) z * walk L (s/2) (Y j) z)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cross_le (s : ℝ) (X Y : Config L N) :
    2 * cross s X Y ≤ selfPair s X + selfPair s Y := by
  simp only [selfPair,factor_cross]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  nlinarith [sq_nonneg ((∑ i, walk L (s/2) (X i) z) - ∑ j, walk L (s/2) (Y j) z)]

variable {g t : ℝ} {n : ℕ}

theorem cross_station (hg : 0 ≤ g) (ht : 0 ≤ t) (k : ℕ) (r : ℝ)
    (X Y : Family (DoubleFilm L n) N → Config L N)
    (hx : ∀ F, cut (two L hg ht n) (micro L N g t ^ k) (fun w => F (X w)) = station L N g t n k F)
    (hy : ∀ F, cut (two L hg ht n) (micro L N g t ^ k) (fun w => F (Y w)) = station L N g t n k F) :
    cut (two L hg ht n) (micro L N g t ^ k) (fun w => cross r (X w) (Y w)) ≤
      station L N g t n k (selfPair r) := by
  have h := cut_mono (two L hg ht n) _ ((micro_sub hg ht).pow k).pos (fun w => cross_le r (X w) (Y w))
  rw [cut_scale,cut_add,hx,hy] at h
  linarith

theorem fee_early (n : ℕ) (t : ℝ) (X : Config L N) :
    diagonalFee n t X = t/2 * ∑ s : MomentPair n, selfPair (instant s*t) X := by
  simp only [diagonalFee,green,← mul_sum,selfPair,cross]
  rw [sum_comm (s := (univ : Finset (MomentPair n)))]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)

theorem fee_late (n : ℕ) (t : ℝ) (X : Config L N) :
    diagonalFee n t X = t/2 * ∑ s : MomentPair n, selfPair ((n-instant s:ℕ)*t) X := by
  rw [fee_early,reflected_quadrature (fun k => selfPair (k*t) X)]

end Dilute
