module

public import Gas.Debt

/-!
# Expectation of the cumulative relative error on long cycles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {F G : Shape → ℝ} {A δ : ℝ} {K j : ℕ}

theorem E_debt (K N : ℕ) (f : Shape → ℝ) :
    E N (fun M => debt K M * f M) =
      ∑ j ∈ Icc (K+1) N, dropAt j * E N (fun M => marked j M * f M) := by
  refine (E_congr (g := fun M => (∑ j ∈ Icc (K+1) N, dropAt j * marked j M) * f M)
    (fun M hm => by rw [debt_expand K hm])).trans ?_
  simp only [sum_mul,mul_assoc,E_sum,E_scale]

theorem E_nonneg {f : Shape → ℝ} (h : ∀ M, 0 ≤ f M) (N : ℕ) : 0 ≤ E N f :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _) (h _)

theorem drop_large (hj : 0 < j) (hn : 0 < N) (h : N < j+j) : dropAt j ≤ 4/(N:ℝ)^2 := by
  rw [drop_eq hj,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : (N:ℝ) ≤ j+j := by exact_mod_cast h.le
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

namespace Smooth
variable (s : Smooth N F G A δ)
include s

theorem budget_pos : 0 ≤ δ := (E_nonneg s.bad N).trans s.small

theorem avg_debt (hn : 0 < N) (K : ℕ) :
    E N (fun M => debt K M * F M) ≤ perCycle K * (2*A + N*δ) + 4/N := by
  have ha := s.pos
  have he := s.budget_pos
  let W (j : ℕ) := E N (fun M => marked j M * F M)
  have hw (j) : 0 ≤ W j := E_nonneg (fun _ => mul_nonneg (marked_nn _ _) (s.nn _)) _
  have hw' : ∑ j ∈ Icc (K+1) N, W j ≤ (N:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega : 1 ≤ K+1) le_rfl)
      (fun j _ _ => hw j)).trans_eq ?_
    rw [show (∑ j ∈ Icc 1 N, W j) = N * E N F from total_marked N F,s.norm,mul_one]
  have h (j : ℕ) (hj : j ∈ Icc (K+1) N) :
      dropAt j * W j ≤ dropAt j * (2*A+N*δ) + 4/(N:ℝ)^2 * W j := by
    have hj' : 0 < j := by rw [mem_Icc] at hj;omega
    have hp := drop_pos hj'
    rcases le_or_gt (j+j) N with hs | hs
    · exact (mul_le_mul_of_nonneg_left (s.marked_small hj' hs) hp.le).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw _)))
    exact (mul_le_mul_of_nonneg_right (drop_large hj' hn hs) (hw _)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [E_debt]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (drop_sum K N) (by positivity))
    ((mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 4/(N:ℝ)^2)).trans_eq (by field_simp))

end Smooth

end Dilute
