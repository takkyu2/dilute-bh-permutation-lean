module

public import Gas.Coupling

/-!
# Summing the expected exchange costs over labels
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g t : ℝ} {n : ℕ}

theorem half_block (hg : 0 ≤ g) (ht : 0 ≤ t) (k : ℕ)
    (r : MomentPair n → ℝ) (X : Family (DoubleFilm L n) N → Config L N)
    (Y : MomentPair n → Family (DoubleFilm L n) N → Config L N)
    (hx : ∀ F, cut (two L hg ht n) (micro L N g t ^ k) (fun w => F (X w)) = station L N g t n k F)
    (hy : ∀ s F, cut (two L hg ht n) (micro L N g t ^ k) (fun w => F (Y s w)) = station L N g t n k F)
    (hr : ∀ Z : Config L N, diagonalFee n t Z = t/2 * ∑ s, selfPair (r s) Z) :
    cut (two L hg ht n) (micro L N g t ^ k)
        (fun w => t/2 * ∑ s, cross (r s) (X w) (Y s w)) ≤
      station L N g t n k (diagonalFee n t) := by
  rw [← hx, cut_scale, cut_sum]
  simp_rw [hr]
  rw [cut_scale,cut_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro s _
  rw [hx]
  exact cross_station hg ht k _ X _ hx (hy s)

theorem sum_bill (S : Segment L (DoubleFilm L n)) (g t : ℝ) (w : Family (DoubleFilm L n) N) :
    (∑ i, bill S g t i w) =
      1.01 * g * (t/2 * (∑ s : MomentPair n, cross (instant s * t)
        (S.start w) (seen L s (Prod.fst ∘ w))) + t/2 *
          ∑ s : MomentPair n, cross ((n-instant s:ℕ)*t) (S.finish w)
            (seen L s (Prod.snd ∘ w))) := by
  simp only [bill,charge,earlyCharge,lateCharge,← mul_sum,sum_add_distrib,cross]
  congr 2
  · rw [sum_comm (s := (univ : Finset (MomentPair n)))]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)
  rw [sum_comm (s := (univ : Finset (MomentPair n)))]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)

theorem bill_total (hg : 0 ≤ g) (ht : 0 ≤ t) (k : ℕ) :
    (∑ i : Fin N, cut (two L hg ht n) (micro L N g t ^ k) (bill (two L hg ht n) g t i)) ≤
      2.02 * g * station L N g t n k (diagonalFee n t) := by
  have h := half_block hg ht k (fun s : MomentPair n => instant s * t)
    (two L hg ht n).start (fun s w => seen L s (Prod.fst ∘ w))
    (cut_start hg ht k) (cut_first hg ht k) (fee_early (L := L) (N := N) n t)
  have l := half_block hg ht k (fun s : MomentPair n => (n-instant s:ℕ)*t)
    (two L hg ht n).finish (fun s w => seen L s (Prod.snd ∘ w))
    (cut_finish hg ht k) (cut_second hg ht k) (fee_late (L := L) (N := N) n t)
  rw [← cut_sum]
  simp_rw [sum_bill]
  rw [cut_scale,cut_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add h l) (by positivity)).trans_eq ?_
  ring

end Dilute
