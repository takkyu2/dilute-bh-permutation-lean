module

public import Gas.Local

/-!
# Products centred at one label
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {p : Law (Config L N)} {C H : ℝ} {f : Site L → Site L → ℝ}

theorem Local.star (a : Local p C) (i : Fin N) (I : Finset (Fin N)) (hi : i ∉ I)
    (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x, ∑ y, f x y ≤ H) :
    (p.avg fun X => ∏ j ∈ I, f (X i) (X j)) ≤
      2*C * (C/volume L * H)^I.card := by
  let v (x : Site L) (j : Fin N) (y : Site L) := if j = i then
    (if y = x then (1:ℝ) else 0) else f x y
  have hv (x j y) : 0 ≤ v x j y := by
    unfold v
    split_ifs <;> first | exact hf _ _ | norm_num
  have h0 : 0 < C := zero_lt_one.trans_le a.one
  have hp := volume_pos L
  have e (x : Site L) :
      2 * (∏ j ∈ insert i I, (C / volume L * ∑ y, v x j y)) ≤
      2 * (C / volume L) * (C / volume L * H)^I.card := by
    rw [prod_insert hi,← mul_assoc,show ∑ y, v x i y = 1 by simp [v],mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => hv _ _ _)) fun j hj => ?_
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    simp only [v,ite_eq_right hn]
    exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
  have he (X : Config L N) (x : Site L) :
      (∏ j ∈ insert i I, v x j (X j)) =
        if X i = x then ∏ j ∈ I, f x (X j) else 0 := by
    rw [prod_insert hi]
    have eq (j) (h : j ∈ I) : v x j (X j) = f x (X j) :=
      ite_eq_right (fun e : j = i => hi (e ▸ h))
    rw [prod_congr rfl eq]
    simp [v,ite_mul]
  have h := sum_le_sum (s := univ) fun x _ =>
    (a.bound (insert i I) (v x) (hv x)).trans (e x)
  rw [← Law.sum] at h
  simp only [he,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.trans_eq (by unfold volume at *;field_simp)

end Dilute
