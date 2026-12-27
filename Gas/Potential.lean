module

public import Gas.Green
public import BH.Line

/-!
# Integrated walk and the finite-volume scattering equation
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {s : ℝ}

def primitive (e s : ℝ) := if e = 0 then s else (1-weight e s)/e

theorem primitive_deriv (e s : ℝ) : HasDerivAt (primitive e) (weight e s) s := by
  unfold primitive
  by_cases he : e = 0
  · subst e; simpa [weight] using (hasDerivAt_id' s)
  have h := ((weight_deriv e s).const_sub 1).div_const e
  simpa [he,mul_div_cancel_left₀ _ he] using h

theorem primitive_mul (e s : ℝ) : primitive e s * e = 1-weight e s := by
  by_cases he : e = 0
  · subst e;simp [weight]
  simp [primitive,he]

def potWalk (s : ℝ) (x y : Site L) :=
  (∑ p, primitive (eig p) s * wave p (x-y)) / volume L

theorem potWalk_deriv (s : ℝ) (x y : Site L) :
    HasDerivAt (fun t => potWalk t x y) (walk L s x y) s := by
  have h := (HasDerivAt.fun_sum (u := univ) fun p _ =>
    (primitive_deriv (eig p) s).mul_const (wave p (x-y))).div_const (volume L)
  simpa only [← walk_fourier,mul_div_cancel_left₀ _ (volume_pos L).ne',potWalk] using h

@[simp] theorem potWalk_zero (x y : Site L) : potWalk 0 x y = 0 := by
  simp [potWalk,primitive,weight]

theorem potWalk_shift (s : ℝ) (x y z : Site L) :
    potWalk s (x+z) (y+z) = potWalk s x y := by simp [potWalk]

theorem potWalk_symm (s : ℝ) (x y : Site L) :
    potWalk s x y = potWalk s y x := by
  have he (p : Site L) : wave p (x-y) = wave p (y-x) := by
    rw [wave,wave,← neg_sub y x,plane_neg,Complex.conj_re]
  simp only [potWalk,he]

theorem potWalk_diag (s : ℝ) (x : Site L) :
    potWalk s x x = potWalk s (0 : Site L) 0 := by simp [potWalk]

theorem potWalk_eq (s : ℝ) (x y : Site L) :
    (lap L *ᵥ (fun u => potWalk s u y)) x = sameSite x y - walk L s x y := by
  have hv := volume_pos L
  apply mul_left_cancel₀ hv.ne'
  rw [mul_sub,walk_fourier, mulVec,dotProduct]
  simp only [potWalk,← mul_div_assoc, ← sum_div,mul_div_cancel₀ _ hv.ne']
  have ht : volume L * sameSite x y = ∑ p, wave p (x-y) := by
    simp [wave_sum,sameSite,mul_ite,sub_eq_zero]
  simp only [mul_sum]
  rw [ht,sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have h := congrFun (wave_eigen p y) x
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp_rw [mul_left_comm (lap L x _) (primitive _ _)]
  rw [← mul_sum,h,← mul_assoc,primitive_mul,sub_mul,one_mul]

theorem potWalk_pos (hs : 0 ≤ s) (x y : Site L) :
    0 ≤ potWalk s x y := by
  have h := rate_cap hs (f := fun t => -potWalk t x y) (b := 0)
    (fun t => (potWalk_deriv t _ _).neg)
    (fun t ht => neg_nonpos.mpr (walk_nonneg ht.1 _ _))
  simpa using h

theorem potWalk_sum (hs : 0 ≤ s) (x : Site L) : ∑ y, potWalk s x y = s := by
  have hh (t : ℝ) : HasDerivAt (fun u => ∑ y, potWalk u x y) 1 t := by
    simpa only [walk_row] using HasDerivAt.fun_sum (u := univ) fun y _ => potWalk_deriv t x y
  have h1 := rate_cap hs hh (b := 1) (by intros;exact le_rfl)
  have h2 := rate_cap hs (fun t => (hh t).neg) (b := -1) (by intros;exact le_rfl)
  simp only [Pi.neg_apply,potWalk_zero,sum_const_zero] at h1 h2
  linarith

theorem potWalk_bound (hs : 0 ≤ s) (h : s ≤ side L^2) (x y : Site L) :
    potWalk s x y ≤ 2 := by
  have ht (p : Site L) : primitive (eig p) s * wave p (x-y) ≤
      (if p = 0 then s else 0) + (eig p)⁻¹ := by
    by_cases hp : p = 0
    · subst p;simp [primitive]
    have he := eig_pos hp
    have hh : primitive (eig p) s ≤ (eig p)⁻¹ := by
      rw [primitive,ite_eq_right he.ne',← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (weight_pos _ _).le) he.le
    have hn : 0 ≤ primitive (eig p) s := by
      rw [primitive,ite_eq_right he.ne']
      exact div_nonneg (sub_nonneg.mpr (by simpa [weight_zero] using weight_anti he.le hs)) he.le
    rw [ite_eq_right hp,zero_add]
    exact (mul_le_of_le_one_right hn (abs_le.mp (wave_abs p _)).2).trans hh
  rw [potWalk,div_le_iff₀ (volume_pos L)]
  refine (sum_le_sum fun p _ => ht p).trans ?_
  rw [sum_add_distrib,zero_in_sum]
  have hv : s ≤ volume L := h.trans (by
    rw [vol]; exact pow_le_pow_right₀ (show 1 ≤ side L by unfold side;linarith) (by decide))
  linarith only [hv,inv_sum L,volume_pos L]

end Dilute
