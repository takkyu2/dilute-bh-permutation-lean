module

public import Gas.Local

/-!
# Single-coordinate conditioning without dividing by a fibre weight
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {p : Law (Config L N)} {C : ℝ}

theorem fibre_bound (p : Law (Config L N)) (i : Fin N) (F R : Config L N → ℝ)
    (h : ∀ X, (∑ x, F (Function.update X i x) * p.pm (Function.update X i x)) ≤
      ∑ x, R (Function.update X i x) * p.pm (Function.update X i x)) :
    p.avg F ≤ p.avg R := by
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [Law.avg,Law.avg,sum_update i,sum_update i]
  exact sum_le_sum fun X _ => h X

theorem fibre_test (p : Law (Config L N)) (i : Fin N) (F : Config L N → ℝ) (b : ℝ)
    (h : ∀ X, (∑ x, F (Function.update X i x) * p.pm (Function.update X i x)) ≤
      b * ∑ x, p.pm (Function.update X i x)) :
    p.avg F ≤ b := by
  rw [← p.const b]
  exact fibre_bound _ i _ _ fun X => (h X).trans_eq (mul_sum _ _ _)

theorem local_of_fibre (p : Law (Config L N)) (hc : 1 ≤ C)
    (h : ∀ i X x, p.pm (Function.update X i x) ≤
      C / volume L * ∑ y, p.pm (Function.update X i y)) : Local p C := by
  refine ⟨hc,?_⟩
  intro I f hf
  have hv := volume_pos L
  have hp : 0 < C := zero_lt_one.trans_le hc
  induction I using Finset.induction_on with
  | empty => simp [Law.const]
  | @insert i I hi ih =>
    let b := C / volume L * ∑ x, f i x
    let k := fun X : Config L N => ∏ j ∈ I, f j (X j)
    have hb : 0 ≤ b := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _ _)
    rw [prod_insert hi,mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hb)
    rw [← Law.smul]
    apply fibre_bound _ i
    intro X
    have he (x) : (∏ j ∈ I, f j (Function.update X i x j)) = k X :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    simp only [prod_insert hi,Function.update_self,he]
    have hh := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h i X x)
      (mul_nonneg (hf i x) (show 0 ≤ k X from prod_nonneg fun _ _ => hf _ _))
    apply hh.trans_eq
    simp only [← sum_mul,← mul_sum]
    ring

end Dilute
