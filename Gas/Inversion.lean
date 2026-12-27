module

public import Gas.Factorial

/-!
# A finite alternating polynomial for a count atom with its exact tail bound
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def ch (x t : ℕ) : ℝ := x.choose t
def atom (m x : ℕ) : ℝ := if x = m then 1 else 0
def coefficient (m t : ℕ) : ℝ := (-1)^t * ch (m+t) m
def atomPoly (m R x : ℕ) := ∑ t ∈ range R, coefficient m t * ch x (m+t)

theorem ch_nn (x t : ℕ) : 0 ≤ ch x t := Nat.cast_nonneg _
theorem atom_nn (m x : ℕ) : 0 ≤ atom m x := by unfold atom;split <;> norm_num

theorem alternating_sum (n R : ℕ) :
    (∑ t ∈ range (R+1), (-1:ℝ)^t * ch (n+1) t) = (-1)^R * ch n R := by
  induction R with
  | zero => simp [ch]
  | succ R ih =>
    rw [sum_range_succ,ih,pow_succ]
    simp only [ch,Nat.choose_succ_succ,Nat.cast_add]
    ring

theorem alternating_error (n R : ℕ) :
    |atom 0 n - ∑ t ∈ range R, (-1:ℝ)^t * ch n t| ≤ ch n R := by
  cases R with
  | zero => simp [atom,ch];split <;> norm_num
  | succ R =>
    cases n with
    | zero => simp [atom,ch,Nat.choose_zero_succ,sum_range_succ']
    | succ n =>
      rw [alternating_sum,atom,ite_eq_right (by omega),zero_sub,abs_neg,abs_mul,abs_pow,
        abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (ch_nn _ _)]
      simp only [ch,Nat.choose_succ_succ,Nat.cast_add]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem ch_join (x m t : ℕ) :
    ch (m+t) m * ch x (m+t) = ch x m * ch (x-m) t := by
  rw [mul_comm,ch,ch,ch,ch,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem atom_error (m R x : ℕ) :
    |atom m x - atomPoly m R x| ≤ ch (m+R) m * ch x (m+R) := by
  have he : atom m x = ch x m * atom 0 (x-m) := by
    rcases lt_trichotomy x m with h|rfl|h
    · simp [atom,ne_of_lt h,ch,Nat.choose_eq_zero_of_lt h]
    · simp [atom,ch]
    simp [atom,ne_of_gt h,show x-m ≠ 0 by omega]
  have hf : atomPoly m R x = ch x m * (∑ t ∈ range R, (-1:ℝ)^t * ch (x-m) t) := by
    rw [atomPoly,mul_sum]
    exact sum_congr rfl fun t _ => by rw [coefficient,mul_assoc,ch_join,mul_left_comm]
  rw [he,hf,← mul_sub,abs_mul,abs_of_nonneg (ch_nn _ _),ch_join]
  exact mul_le_mul_of_nonneg_left (alternating_error _ _) (ch_nn _ _)

end Dilute
