module

public import Gas.Average
public import Gas.Overlap
public import Gas.AllCharges

/-!
# Same-cycle inequality at fixed mesh before normalization
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g t : ℝ} {n : ℕ} {i j : Fin N}

theorem Half.named (a : Half L n t) (hg : 0 ≤ g) (k : ℕ)
    (ne : i ≠ j) (r : ℝ) :
    let M := micro L N g t ^ (n+n+k)
    let S := two L hg a.pos.le n
    let D := micro L N g t ^ k
    (1+r-0.02-2.02*g) * circle M ≤ Real.exp r * overlap M i j +
      (cut S D (bill S g t i) + cut S D (bill S g t j)) := by
  have ha : uniformLabels (micro L N g t) := micro_relabel g t
  have h := close_swap _ _ (ha.iterate k) ((micro_sub hg a.pos.le).pow k).pos
    i j (fun X Y => a.swap hg r X Y ne)
  rw [two_matrix, ← pow_add] at h
  dsimp only
  rw [← map_add]
  exact h

def joint (A : Raw L N) (i j : Fin N) :=
  ∑ π : Perm N, if π.SameCycle i j then twisted A π else 0

theorem Half.joined (a : Half L n t) (hg : 0 ≤ g) (k : ℕ)
    (ne : i ≠ j) (r : ℝ) :
    let M := micro L N g t ^ (n+n+k)
    N * ((1+r-0.02-2.02*g) * circle M) ≤
      N * (Real.exp r * (2 * joint M i j)) +
        4.04 * g * circle (diagonal (diagonalFee n t) * M) := by
  let M := micro L N g t ^ (n+n+k)
  let S := two L hg a.pos.le n
  let D := micro L N g t ^ k
  let f (i : Fin N) := cut S D (bill S g t i)
  have hu : uniformLabels M := uniformLabels.iterate (micro_relabel g t) _
  have h (σ : Perm N) :
      (1+r-0.02-2.02*g) * circle M ≤ Real.exp r * overlap M i j + (f (σ i) + f (σ j)) := by
    rw [← overlap_conj hu σ i j]
    exact a.named hg k (σ.injective.ne ne) r
  have hp : ∀ π, 0 ≤ twisted M π :=
    fun π => sum_nonneg fun _ _ => ((micro_sub hg a.pos.le).pow _).pos _ _
  refine (avg_pair f i j h).trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (overlap_le (twisted M) hp i j) (Real.exp_pos _).le) (by positivity)) ?_)
  refine (mul_le_mul_of_nonneg_left (bill_total (L := L) (n := n) (N := N)
    hg a.pos.le k) zero_le_two).trans_eq ?_
  simp only [station]
  ring

end Dilute
