module

public import Gas.BulkInsert
public import Gas.Polar

/-!
# The fugacity penalty pays for any number of deleted labels
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


theorem zero_field : Weak (g*rho L N) (0 : Landscape L) := by
  intro x; simpa only [Pi.zero_apply, abs_zero] using a.u0.le

theorem chemical (k : ℕ) :
    pot (extH N g (0 : Landscape L)) β - pot (extH (N-k) g (0 : Landscape L)) β ≤
      k*(D^12*(g*rho L N)) := by
  have hd := a.d0
  have hu := a.u0
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases he : N ≤ 2*(N-(k+1))
    · have hi := a.insert (Nat.sub_le N (k+1)) he a.zero_field
      have hn := a.count
      have ht : 0 < N := Nat.cast_pos.mp hn
      unfold increment at hi
      rw [show N-(k+1)+1 = N-k by omega] at hi
      rw [Nat.cast_succ]
      linarith only [hi,ih]
    have hk : (N:ℝ) ≤ 2*((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 2*(k+1))
    linarith only [a.free_above le_rfl a.zero_field,a.free_below (Nat.sub_le N (k+1)) a.zero_field,
      mul_le_mul_of_nonneg_right hk hu.le,
      mul_le_mul_of_nonneg_right (a.big.trans (a.d_le (by decide : 12 ≠ 0)))
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k+1)) hu.le),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k+1)) hu.le]

theorem activity (k : ℕ) :
    Real.exp (-(β*(k*(D^14*(g*rho L N))))) * sectorZ L (N-k) g β *
      Real.exp (6*k) ≤ sectorZ L N g β := by
  have hh := a.chemical k
  have hd := a.d0
  have ht := a.warm
  have hu := a.u0
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have he : D^12+6*D ≤ D^14 := by
    linarith only [a.d_le (by decide : 12 ≠ 0),a.grow (by decide : 13 ≤ 14),
      mul_le_mul_of_nonneg_right a.big (pow_nonneg hd.le 12),pow_pos hd 12]
  have hf : Real.log (sectorZ L (N-k) g β) - Real.log (sectorZ L N g β) ≤
      k*(D^12*(g*rho L N))*β := by
    unfold pot at hh
    change -Real.log (sectorZ L N g β)/β - -Real.log (sectorZ L (N-k) g β)/β ≤ _ at hh
    rw [← sub_div,div_le_iff₀ ht] at hh
    linarith only [hh]
  conv_lhs => lhs;rhs;rw [← Real.exp_log (sector_pos L (N-k) g β)]
  conv_rhs => rw [← Real.exp_log (sector_pos L N g β)]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hf,mul_le_mul_of_nonneg_right a.scaled hk,
    mul_le_mul_of_nonneg_right he (mul_nonneg hk (mul_pos ht hu).le)]

end Bulk

end Dilute
