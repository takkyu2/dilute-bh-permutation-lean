module

public import Gas.Width
public import Gas.Cost
public import Gas.Vacuum

/-!
# Uniform canonical particle removal at diffusive temperatures
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β D : ℝ}

theorem Regime.cost (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) :
    increment N g β (0 : Landscape L) ≤ D^38 / side L^2 := by
  have hs := side_pos L
  have hd := a.pos
  have hb := a.warm
  by_cases hn : N = 0
  · subst N;exact (add_one L g hb).trans (by positivity)
  let f := sweep (L+3) (offer N g β (0 : Landscape L))
  let M := (N+1:ℝ)*volume L^2
  have hv := volume_pos L
  have hm : 0 < M := by unfold M; positivity
  have hp : M ≤ D^30 * f := a.probe hl (Nat.pos_of_ne_zero hn)
  have hf := pos_of_mul_pos_right (hm.trans_le hp) (by positivity : (0:ℝ) ≤ D^30)
  have ht := insertion N (L+3) g hb (0 : Landscape L)
  have ht' : sweep (L+3) (oneBody (N+1) g β (0 : Landscape L)) ≤ M := by
    refine (sweep_coh _ _ _ _ le_rfl).2.trans_eq ?_
    unfold M;rw [vol,side];push_cast; ring
  have hk := ht.trans (add_le_add (mul_le_mul_of_nonneg_left
    (a.insert_cost (Nat.pos_of_ne_zero hn)) hb.le) ht')
  change (1+β*increment N g β (0 : Landscape L))*f ≤ β*(D^6/side L^2 * M)+M at hk
  have hm' : β*(D^6/side L^2 * M)+M ≤ β*(D^38/side L^2)*f := by
    have ht'' : M ≤ β*(D/side L^2 * M) := by
      rw [← mul_assoc,← mul_div_assoc]
      exact le_mul_of_one_le_left hm.le (by rw [one_le_div (by positivity),mul_comm]; exact a.time)
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (by positivity)) hb.le)
      (ht''.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
        (by positivity)) hb.le))).trans ?_
    have he : D^36 + D^31 ≤ D^38 := by
      have h : D^31 ≤ D^36 := pow_le_pow_right₀ a.d1 (by norm_num)
      have h' : 2 ≤ D^2 := by nlinarith [a.big]
      linarith only [h,mul_le_mul_of_nonneg_right h' (pow_nonneg hd.le 36)]
    convert mul_le_mul_of_nonneg_left he (show 0 ≤ β*f/side L^2 by positivity) using 1 <;> ring
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_left zero_le_one).trans
    (le_of_mul_le_mul_right (hk.trans hm') hf)) hb

theorem Regime.remove_log (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (k : ℕ) :
    Real.log (sectorZ L (N-k) g β) - Real.log (sectorZ L N g β) ≤
      k*(D^38 / side L^2)*β := by
  have h := a.warm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul,add_mul]
    rcases le_or_gt N k with he | he
    · rw [Nat.sub_eq_zero_of_le he] at ih
      rw [Nat.sub_eq_zero_of_le (by omega : N ≤ k+1)]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
    have hh := (a.fewer (show N-(k+1) ≤ N by omega)).cost hl
    have h1 := mul_le_mul_of_nonneg_right hh h.le
    rw [← log_increment _ _ _ h,show N-(k+1)+1 = N-k by omega] at h1
    linarith only [h1,ih]

theorem Regime.remove (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) (k : ℕ) :
    Real.exp (-(β*(k*(D^38 / side L^2)))) * sectorZ L (N-k) g β ≤ sectorZ L N g β := by
  conv_lhs => rhs; rw [← Real.exp_log (sector_pos L (N-k) g β)]
  rw [← Real.exp_add]
  conv_rhs => rw [← Real.exp_log (sector_pos L N g β)]
  rw [Real.exp_le_exp]
  linarith only [a.remove_log hl k]

end Dilute
