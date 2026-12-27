module

public import Gas.Remainder
public import Gas.Star

/-!
# Bounding signed contributions by a geometric series
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {C H b : ℝ} {p : Law (Config L N)} {f : Site L → Site L → ℝ}

theorem Local.small (a : Local p C) (i : Fin N) (I : Finset (Fin N)) (hi : i ∉ I)
    (hs : ∀ x, ∑ y, |f x y| ≤ H) (h : N*(C/volume L * H) ≤ b) (hb : b ≤ 1/2) :
    (p.avg fun X => |above I (fun j => f (X i) (X j))|) ≤ 4*C*b ∧
    (p.avg fun X => |second I (fun j => f (X i) (X j))|) ≤ 2*C*b^2 := by
  have hp := a.one
  have hc : 0 < C := by linarith
  have hv := volume_pos L
  have hh : 0 ≤ H := (sum_nonneg fun _ _ => abs_nonneg _).trans (hs 0)
  let r := C/volume L * H
  have hr : 0 ≤ r := by unfold r;positivity
  have hm : I.card * r ≤ b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_finset_fin_le I)) hr).trans h
  let F (X : Config L N) (j : Fin N) := |f (X i) (X j)|
  have ht (K) (hk : K ⊆ I) : (p.avg fun X => ∏ j ∈ K, F X j) ≤ 2*C * r^K.card :=
    a.star i K (fun e => hi (hk e)) (fun _ _ => abs_nonneg _) hs
  constructor
  · refine (p.mono fun X => (abs_remainder I (fun j => f (X i) (X j))).1).trans ?_
    have hz := prod_top p F I ∅ (by simp) (C := 2*C) (b := r) (by simpa using ht)
    simp only [prod_empty,mul_one,card_empty,pow_zero] at hz
    apply hz.trans
    linarith only [mul_le_mul_of_nonneg_left (exp_low I.card hr (hm.trans hb)) hc.le,
      mul_le_mul_of_nonneg_left hm hc.le]
  refine (p.mono fun X => (abs_remainder I (fun j => f (X i) (X j))).2).trans ?_
  exact (prod_second p F I ht (by positivity) hr (hm.trans hb)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by positivity))

end Dilute
