module

public import Gas.SoftTags

/-!
# Two weighted bounds for one lowering operator
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {p : Landscape L} {s t R u : ℝ} (e : Slots N k)

theorem marked_forward (hp : Soft u p) (hs : 0 ≤ s) (v : Vec L N) :
    (N.choose k : ℝ) * s^k * (∑ X, siteProd p (tags e X) *
      (Real.exp (-(t*countW p (pack X)))*(B L N *ᵥ v) X^2)) ≤ tilted p (s-t) v := by
  let F := fun m => Real.exp (-(t*countW p m))*(v m / Real.sqrt (copies m))^2
  have hx := subset_factor e p F hp.nn (fun _ => by unfold F; positivity) hs
  simp only [F,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    ← sub_eq_add_neg,← sub_mul] at hx
  rw [← tilted_eq]
  simp only [B_mulVec]
  exact hx

theorem marked_backward (hp : Soft u p) (ht : 0 ≤ t) (hr : (∑ x, p x) ≤ R) (w : Vec L (N-k)) :
    (∑ X, siteProd p (tags e X) *
      (Real.exp (t*countW p (pack X))*(B L (N-k) *ᵥ w) (rest e X)^2)) ≤
      R^k * (Real.exp (t*k) * tilted p t w) := by
  have he := sum_split e (siteProd p)
    (fun Y => Real.exp (t*k) * (Real.exp (t*countW p (pack Y)) * (B L (N-k) *ᵥ w) Y^2))
  rw [siteProd_sum,← mul_sum,tilted_eq] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun x _ => hp.nn x) hr k)
    (mul_nonneg (Real.exp_pos _).le (tilted_nn _ _ _)))
  rw [← he]
  apply sum_le_sum
  intro X _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp.nn _)
  rw [← mul_assoc,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((count_split e p X).le.trans
      (add_le_add_left (count_cap p hp.le _) _)) ht)) (sq_nonneg _)

theorem lowerSoft_schwarz (hp : Soft u p) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : (∑ x, p x) ≤ R)
    (hr0 : 0 < R) (v : Vec L N) (w : Vec L (N-k)) :
    (N.choose k : ℝ)*(s/R)^k * (w ⬝ᵥ (lowerSoft e p *ᵥ v))^2 ≤
      tilted p (s-t) v * (Real.exp (t*k) * tilted p t w) := by
  rw [lowerSoft_pair,div_pow,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hr0 _)]
  have h := split_cauchy (fun X => siteProd p (tags e X)) (B L N *ᵥ v)
    (fun X => (B L (N-k) *ᵥ w) (rest e X)) (fun X => t * countW p (pack X))
    (fun _ => prod_nonneg fun _ _ => hp.nn _)
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← mul_assoc]
  refine (mul_le_mul (marked_forward e hp hs v) (marked_backward e hp ht hr w)
    (sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hp.nn _)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) (tilted_nn _ _ _)).trans_eq ?_
  ring

theorem sq_cancel_of_nn {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (he : y*x^2 ≤ x*z) :
    y*x ≤ z := by
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hz
  apply le_of_mul_le_mul_left _ h
  linarith only [he]

theorem lowerSoft_forward (hp : Soft u p) (hs : 0 ≤ s) (hr : (∑ x, p x) ≤ R)
    (hr0 : 0 < R) (v : Vec L N) :
    (N.choose k : ℝ)*(s/R)^k * ((lowerSoft e p *ᵥ v) ⬝ᵥ (lowerSoft e p *ᵥ v)) ≤
      tilted p s v := by
  have h := lowerSoft_schwarz e hp hs le_rfl hr hr0 v (lowerSoft e p *ᵥ v)
  rw [sub_zero,zero_mul,Real.exp_zero,one_mul,tilted_zero,mul_comm (tilted _ _ _)] at h
  exact sq_cancel_of_nn (by simp only [dotProduct,← sq]; positivity) (tilted_nn _ _ _) h

theorem lowerSoft_reverse (hp : Soft u p) (hs : 0 ≤ s) (hr : (∑ x, p x) ≤ R)
    (hr0 : 0 < R) (w : Vec L (N-k)) :
    (N.choose k : ℝ)*(s/R)^k * (((lowerSoft e p)ᵀ *ᵥ w) ⬝ᵥ ((lowerSoft e p)ᵀ *ᵥ w)) ≤
      Real.exp (s*k)*tilted p s w := by
  have h := lowerSoft_schwarz e hp hs hs hr hr0 ((lowerSoft e p)ᵀ *ᵥ w) w
  rw [sub_self,tilted_zero,dotProduct_mulVec,← mulVec_transpose] at h
  exact sq_cancel_of_nn (by simp only [dotProduct,← sq]; positivity)
    (mul_nonneg (Real.exp_pos _).le (tilted_nn _ _ _)) h

end Dilute
