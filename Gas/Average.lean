module

public import Gas.Canonical

/-!
# Cost of two uniformly chosen distinct labels
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

theorem sum_uniform (f : Fin N → ℝ) (i : Fin N) :
    N * (∑ σ : Perm N, f (σ i)) = order N * ∑ k, f k := by
  have he (j : Fin N) : (∑ σ : Perm N, f (σ j)) = ∑ σ : Perm N, f (σ i) := by
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => f (σ i))
  calc
    _ = ∑ j : Fin N, ∑ σ : Perm N, f (σ j) := by simp only [he,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp _ f,sum_const,card_univ,nsmul_eq_mul,order]

theorem avg_pair (f : Fin N → ℝ) (i j : Fin N) {x y : ℝ}
    (h : ∀ σ : Perm N, x ≤ y + (f (σ i) + f (σ j))) :
    N * x ≤ N * y + 2 * ∑ k, f k := by
  have hs := sum_le_sum (s := univ) fun σ _ => h σ
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hn := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)
  apply le_of_mul_le_mul_left _ (order_pos N)
  change (N:ℝ) * (order N * x) ≤ N * (order N * y + _) at hn
  linarith only [hn,sum_uniform f i,sum_uniform f j]

end Dilute
