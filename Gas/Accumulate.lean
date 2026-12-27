module

public import Gas.LongMean

/-!
# Summing the relative and exceptional errors when one large cycle absorbs the others
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {F G : Shape → ℝ} {A δ : ℝ} {a b K : ℕ} {M U V : Shape}

theorem scalar_join {x y A B : ℝ} {a : ℕ} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hb : 0 ≤ B)
    (ht : 16*A*perCycle a ≤ 1)
    (h : a * |y-x| ≤ A*(x+y) + a*A*(B+B)) :
    |y-x| ≤ 8*A*perCycle a*x + 8*A*B := by
  have he : (a:ℝ)⁻¹ ≤ 2 * perCycle a := by
    rw [perCycle,← mul_div_assoc,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]
  have hc := mul_le_mul_of_nonneg_left h (inv_pos.mpr (Nat.cast_pos.mpr ha :
    (0:ℝ) < a)).le
  rw [mul_add,inv_mul_cancel_left₀ (Nat.cast_pos.mpr ha).ne',mul_assoc (a:ℝ),
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr ha).ne'] at hc
  have hp := per_pos a
  linarith only [hc,mul_le_mul_of_nonneg_right he (show 0 ≤ A*(x+y) by positivity),
    mul_le_mul_of_nonneg_left (le_abs_self (y-x)) (show 0 ≤ 2*A*perCycle a by positivity),
    mul_le_mul_of_nonneg_right ht (abs_nonneg (y-x)),mul_nonneg hA hb,abs_nonneg (y-x)]

theorem scalar_accumulate {x y z A B d e c : ℝ} (ht : 16*A*e ≤ 1) (hc : 0 ≤ 16*A*e)
    (h : |y-x| ≤ 8*A*d*x + 8*A*B)
    (hi : |z-y| ≤ 16*A*e*y + 16*A*c*B) :
    |z-x| ≤ 16*A*(d+e)*x + 16*A*(c+1)*B := by
  refine (abs_sub_le _ y _).trans ?_
  linarith only [hi,h,mul_le_mul_of_nonneg_right ht (abs_nonneg (y-x)),
    mul_le_mul_of_nonneg_left (le_abs_self (y-x)) hc]

namespace Smooth
variable (s : Smooth N F G A δ)
include s

theorem absorb (h : b ::ₘ (U+V) ∈ classes N) (hm : U+V ≤ M)
    (hs : ∀ i ∈ U, K < i ∧ i ≤ b) (ht : 16*A*debt K U ≤ 1) :
    |F ((b+U.sum) ::ₘ V) - F (b ::ₘ (U+V))| ≤
      16*A*debt K U*F (b ::ₘ (U+V)) + 16*A*U.card*bank N G M := by
  have ha := s.pos
  induction U using Multiset.induction_on generalizing b with
  | empty => simp [debt,cycleCensus]
  | cons i U ih =>
    obtain ⟨hi,hib⟩ := hs i (Multiset.mem_cons_self _ _)
    have hi' := Nat.zero_lt_of_lt hi
    rw [Multiset.cons_add] at h hm
    have h0 := h
    rw [Multiset.cons_swap] at h0
    have he : (i+b) ::ₘ (U+V) ∈ classes N := by
      rw [mem_classes,positive_cons,Multiset.sum_cons]
      rw [mem_classes,positive_cons,positive_cons,Multiset.sum_cons,Multiset.sum_cons] at h0
      exact ⟨⟨by omega,h0.1.2.2⟩,by omega⟩
    have hm' : U+V ≤ M := le_trans (Multiset.le_cons_self _ _) hm
    have h1 := bank_get s.bad h hm
    have h2 := bank_get s.bad he hm'
    have h3 := s.slope h0 hib
    rw [Multiset.cons_swap i b] at h3
    rw [debt_cons,ite_eq_left hi,mul_add (16*A)] at ht
    have hd := debt_nn K U
    have hp := per_pos i
    have ht' : 16*A*debt K U ≤ 1 := by linarith only [ht,show 0 ≤ 16*A*perCycle i by positivity]
    have hh := ih he hm' (fun j hj => by
      obtain ⟨h1,h2⟩ := hs j (Multiset.mem_cons_of_mem hj)
      exact ⟨h1,by omega⟩) ht'
    rw [Multiset.cons_add,Multiset.sum_cons,show b+(i+U.sum)=i+b+U.sum by omega,
      debt_cons,ite_eq_left hi,Multiset.card_cons,Nat.cast_succ]
    refine scalar_accumulate ht' (by positivity) ?_ hh
    refine scalar_join hi' (s.nn _) (s.nn _) ha.le (bank_nn s.bad _ _) ?_
      (h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (by positivity)) _))
    linarith only [ht,show 0 ≤ 16*A*debt K U by positivity]

end Smooth

end Dilute
