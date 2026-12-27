module

public import Gas.WindowFilms

/-!
# An exponential-moment test for additive functionals of named paths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem subset_bound (F : Finset (Fin N) → ℝ) {b : ℝ}
    (hf : ∀ I, (N.choose I.card : ℝ)*F I ≤ b) :
    (∑ I ∈ (univ : Finset (Fin N)).powerset, F I) ≤ ((N:ℝ)+1)*b := by
  rw [sum_powerset,card_univ,Fintype.card_fin]
  have hm (j : ℕ) (hj : j ∈ range (N+1)) :
      (∑ I ∈ (univ : Finset (Fin N)).powersetCard j, F I) ≤ b := by
    have hp : 0 < (N.choose j : ℝ) := Nat.cast_pos.mpr
      (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    apply (sum_le_sum (g:=fun _ => b) fun I hi => ?_).trans_eq
    · rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simpa only [(mem_powersetCard.mp hi).2] using hf I
  refine (sum_le_sum hm).trans_eq ?_
  simp

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {S : ∀ n, Segment L (Ω n)}
  {U : ℕ → Raw L N} {g β h D s R r : ℝ} {p : Landscape L}

theorem Bulk.product_test (a : Bulk L N g β h D) (win : WindowFilms L N g β r Ω S U)
    (hp : Soft (g*rho L N) p) (hs : 0 < s)
    (hs' : 2*s ≤ 1/D^2) (hr : (∑ x, p x) ≤ R) (hr0 : 0 < R) :
    ∀ᶠ n in atTop, ∀ (f : Ω n → ℝ), (∀ i, 0 ≤ f i) →
      (∀ x y, (S n).single f x y ≤ allowance L N g D s R r * p x * p y) →
      cut (S n) (U n) (fun w => ∏ i, (1 + f (w i))) ≤
        ((N:ℝ)+1)*(3*markBudget L N g β D s R) := by
  filter_upwards [Filter.eventually_all.mpr (fun I => a.within_subset win I hp hs hs' hr hr0)]
    with n hn
  intro f hf hp'
  let F := fun (I : Finset (Fin N)) (w : Family (Ω n) N) => ∏ i ∈ I, f (w i)
  have he : (fun w : Family (Ω n) N => ∏ i, (1+f (w i))) =
      ∑ I ∈ (univ : Finset (Fin N)).powerset, F I := by
    funext w
    simp only [F,Finset.sum_apply,prod_one_add]
  rw [he,map_sum]
  exact subset_bound _ fun I => hn I f hf hp'

theorem Bulk.path_mgf (a : Bulk L N g β h D) (win : WindowFilms L N g β r Ω S U)
    (hp : Soft (g*rho L N) p) (hs : 0 < s)
    (hs' : 2*s ≤ 1/D^2) (hr : (∑ x, p x) ≤ R) (hr0 : 0 < R) :
    ∀ᶠ n in atTop, ∀ (f : Ω n → ℝ), (∀ i, 0 ≤ f i) →
      (∀ x y, (S n).single (fun i => Real.exp (f i)-1) x y ≤
        allowance L N g D s R r * p x * p y) →
      cut (S n) (U n) (fun w => Real.exp (∑ i, f (w i))) ≤
        ((N:ℝ)+1)*(3*markBudget L N g β D s R) := by
  filter_upwards [a.product_test win hp hs hs' hr hr0] with n hn
  intro f hf hp'
  simpa only [show ∀ x : ℝ, 1+(x-1)=x from fun _ => by ring,Real.exp_sum] using
    hn _ (fun i => sub_nonneg.mpr (Real.one_le_exp (hf i))) hp'

end Dilute
