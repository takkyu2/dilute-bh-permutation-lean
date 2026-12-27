module

public import Gas.SoftTail

/-!
# From an upper tail to the exponential moment of a soft occupation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem weak_tail_sum {ι : Type} [Fintype ι] (p f : ι → ℝ) {K : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hk : 0 ≤ K)
    (ht : ∀ x, f x^2 * (∑ y, if f x ≤ f y then p y else 0) ≤ K^2)
    (S : Finset ι) : ∑ x ∈ S, p x * f x ≤ 2*K*Real.sqrt (∑ x ∈ S, p x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,hmin⟩ := exists_min_image S f h
    have he := ih (S.erase x) (erase_ssubset hx)
    have hm : ∑ y ∈ S, p y ≤ ∑ y, if f x ≤ f y then p y else 0 := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨mem_univ y,hmin y hy⟩)
        (fun _ _ _ => hp _)
    have hu := (mul_le_mul_of_nonneg_left hm (sq_nonneg (f x))).trans (ht x)
    let a := Real.sqrt (∑ y ∈ S, p y)
    let b := Real.sqrt (∑ y ∈ S.erase x, p y)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have ha' : a^2 = ∑ y ∈ S, p y := Real.sq_sqrt (sum_nonneg fun _ _ => hp _)
    have hb' : b^2 = ∑ y ∈ S.erase x, p y := Real.sq_sqrt (sum_nonneg fun _ _ => hp _)
    have hed : p x + b^2 = a^2 := by rw [ha',hb',add_sum_erase _ p hx]
    have hd : p x = (a-b)*(a+b) := by linarith only [hed]
    have hba : b ≤ a := by
      apply le_of_sq_le_sq _ ha
      linarith only [hed,hp x]
    have h1 : a*f x ≤ K := by
      apply le_of_sq_le_sq _ hk
      rw [mul_pow,ha',mul_comm]; exact hu
    have h2 : (a+b)*f x ≤ 2*K := by
      rcases le_total (f x) 0 with h'|h'
      · exact (mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha hb) h').trans (by positivity)
      linarith only [h1,mul_le_mul_of_nonneg_right hba h']
    rw [← add_sum_erase _ _ hx,hd,mul_assoc]
    change _ ≤ 2*K*a
    change _ ≤ 2*K*b at he
    linarith only [he,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hba)]

theorem tail_moment {ι : Type} [Fintype ι] (p X : ι → ℝ) {a b K : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (ha : 0 < a) (hb : 2*a ≤ b) (hk : 0 ≤ K)
    (ht : ∀ z, K ≤ z → (∑ y, if z ≤ X y then p y else 0) ≤ Real.exp (-(b*z))) :
    (∑ x, p x * Real.exp (a*X x)) ≤ 2*Real.exp (a*K) := by
  have he (x) : Real.exp (a*X x)^2 *
      (∑ y, if Real.exp (a*X x) ≤ Real.exp (a*X y) then p y else 0) ≤ Real.exp (a*K)^2 := by
    simp only [Real.exp_le_exp,mul_le_mul_iff_right₀ ha,sq,← Real.exp_add]
    rcases le_total K (X x) with h|h
    · apply (mul_le_mul_of_nonneg_left (ht _ h) (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hb (hk.trans h),mul_nonneg ha.le hk]
    have hh : ∑ y, (if X x ≤ X y then p y else 0) ≤ 1 :=
      (sum_le_sum (s:=univ) fun y _ => show (if X x ≤ X y then p y else 0) ≤ p y by split <;> first | exact le_rfl | exact hp y).trans hs.le
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hh).trans (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left h ha.le]))
  simpa only [hs,Real.sqrt_one,mul_one] using
    weak_tail_sum p (fun x => Real.exp (a*X x)) hp (Real.exp_pos _).le he univ

namespace Bulk
variable {g β h D : ℝ} {j : ℕ} {p : Landscape L} (a : Bulk L N g β h D)
include a

theorem soft_moment (hj : j ≤ N) (hj' : 3*N ≤ 4*j) (hp : Soft (g*rho L N) p)
    {s : ℝ} (hs : 0 < s) (hs' : 2*s ≤ 1/D^2) :
    testAvg (N:=j) g β 0 (fun m => Real.exp (s*countW p m)) ≤
      2*Real.exp (s*(8*(D^17*rho L N)*∑ x, p x)) := by
  have hd := a.d0
  have hr := a.ρ
  have hg := sum_nonneg (s:=univ) fun x _ => hp.nn x
  rw [testAvg_diag]
  apply tail_moment _ _ (Gibbs_pos_diag _ a.warm.le _) (Gibbs_trace (ext_symm _ _ _) _)
    hs hs' (by positivity)
  intro z hz
  rw [ext_state L j g a.warm,mul_comm (1/D^2),← mul_div_assoc,mul_one]
  exact a.soft_upper hj hj' hp hz

end Bulk

end Dilute
