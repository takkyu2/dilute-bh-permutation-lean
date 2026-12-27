module

public import Gas.Bank

/-!
# A summable per-cycle cost for successive joins
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {K j : ℕ} {M U : Shape}

def perCycle (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)
def dropAt (j : ℕ) : ℝ := 1 / (j:ℝ) - perCycle j
def debt (K : ℕ) (M : Shape) := cycleCensus M (fun j => if K < j then dropAt j else 0)

theorem per_pos (j : ℕ) : 0 < perCycle j := by unfold perCycle;positivity

theorem drop_eq (hj : 0 < j) : dropAt j = 1 / ((j:ℝ)*(j+1)) := by
  unfold dropAt perCycle
  field_simp
  ring

theorem drop_pos (hj : 0 < j) : 0 < dropAt j := by rw [drop_eq hj]; positivity

theorem drop_mul (hj : 0 < j) : j * dropAt j = perCycle j := by
  rw [drop_eq hj,perCycle];field_simp

theorem debt_cons (K j : ℕ) (M : Shape) :
    debt K (j ::ₘ M) = (if K < j then perCycle j else 0) + debt K M := by
  rw [debt,cycleCensus_cons]
  split_ifs with hj
  · rw [drop_mul (Nat.zero_lt_of_lt hj)];rfl
  rw [mul_zero];rfl

theorem debt_add (K : ℕ) (M U : Shape) : debt K (M+U) = debt K M + debt K U :=
  cycleCensus_add _ _ _

theorem debt_nn (K : ℕ) (M : Shape) : 0 ≤ debt K M := by
  induction M using Multiset.induction_on with
  | empty => simp [debt,cycleCensus]
  | cons j M ih =>
    rw [debt_cons];exact add_nonneg (by split; exact (per_pos _).le;exact le_rfl) ih

theorem debt_le (K : ℕ) (h : U ≤ M) : debt K U ≤ debt K M := by
  obtain ⟨V,rfl⟩ := exists_add_of_le h
  rw [debt_add];exact le_add_of_nonneg_right (debt_nn _ _)

theorem debt_expand (K : ℕ) (h : M ∈ classes N) :
    debt K M = ∑ j ∈ Icc (K+1) N, dropAt j * marked j M := by
  obtain ⟨π,rfl⟩ := representative h
  have he (j) : marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  rw [debt,cycleCensus_perm]
  simp only [he,mul_sum]
  rw [sum_comm (s := Icc _ _)]
  refine sum_congr rfl fun i _ => ?_
  have hl : len π i ≤ N := by simpa [len] using card_le_univ (orbit π i)
  simp [indicator,mul_ite,hl]

theorem drop_sum (K N : ℕ) : (∑ j ∈ Icc (K+1) N, dropAt j) ≤ perCycle K := by
  by_cases h : K ≤ N
  · have he : (∑ j ∈ Icc (K+1) N, dropAt j) = perCycle K - perCycle N := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [← insert_Icc_right_eq_Icc_add_one (Nat.succ_le_succ hn),sum_insert (by simp),ih]
        simp only [dropAt,perCycle,Nat.cast_add,Nat.cast_one];ring
    rw [he];exact sub_le_self _ (per_pos _).le
  rw [Icc_eq_empty_of_lt (by omega),sum_empty];exact (per_pos _).le

end Dilute
