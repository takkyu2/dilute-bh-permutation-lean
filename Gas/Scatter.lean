module

public import Gas.Gradient

/-!
# Finite-volume two-body scattering, with a smooth heat cutoff
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

def coupling (L : ℕ) (g r : ℝ) : ℝ :=
  g / (1 + g/2 * potWalk (r^2) (0 : Site L) 0)

def corr (g r : ℝ) (x y : Site L) : ℝ :=
  1 - coupling L g r / 2 * potWalk (r^2) x y

variable {g r : ℝ}

theorem coupling_pos (L : ℕ) (hg : 0 ≤ g) (r : ℝ) : 0 ≤ coupling L g r := by
  have := potWalk_pos (sq_nonneg r) (0 : Site L) 0
  unfold coupling;positivity

theorem coupling_le (L : ℕ) (hg : 0 ≤ g) (r : ℝ) : coupling L g r ≤ g := by
  have := potWalk_pos (sq_nonneg r) (0 : Site L) 0
  exact div_le_self hg (le_add_of_nonneg_right (by positivity))

theorem corr_symm (g r : ℝ) (x y : Site L) : corr g r x y = corr g r y x := by
  rw [corr,corr,potWalk_symm _ x]

theorem corr_top (hg : 0 ≤ g) (r : ℝ) (x y : Site L) : corr g r x y ≤ 1 :=
  sub_le_self _ (mul_nonneg (div_nonneg (coupling_pos _ hg _) zero_le_two) (potWalk_pos (sq_nonneg _) _ _))

theorem corr_site (hg : 0 ≤ g) (r : ℝ) (x : Site L) :
    corr g r x x = 1 / (1 + g/2 * potWalk (r^2) (0 : Site L) 0) := by
  have := potWalk_pos (sq_nonneg r) (0 : Site L) 0
  rw [corr,coupling,potWalk_diag (r^2) x]
  field_simp
  ring

theorem corr_floor (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (x y : Site L) :
    1/(1+g) ≤ corr g r x y := by
  have hm : potWalk (r^2) x y ≤ potWalk (r^2) x x := by
    have h := rate_cap (sq_nonneg r) (b := 0)
      (fun t => (potWalk_deriv t x y).sub (potWalk_deriv t x x))
      (fun t _ => sub_nonpos.mpr (walk_top t x y))
    simpa using h
  have h := sub_le_sub_left (mul_le_mul_of_nonneg_left hm
    (div_nonneg (coupling_pos L hg r) zero_le_two)) 1
  change corr g r x x ≤ corr g r x y at h
  rw [corr_site hg] at h
  have := potWalk_pos (sq_nonneg r) (0 : Site L) 0
  exact (one_div_le_one_div_of_le (by positivity) (by
    nlinarith [potWalk_bound (sq_nonneg r) hr (0 : Site L) 0])).trans h

theorem corr_pos (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (x y : Site L) :
    0 < corr g r x y := lt_of_lt_of_le (by positivity) (corr_floor hg hr _ _)

theorem corr_sum (L : ℕ) (hg : 0 ≤ g) (r : ℝ) (x : Site L) :
    ∑ y, (1-corr g r x y) ≤ g * r^2 := by
  simp only [corr,sub_sub_cancel, ← mul_sum,potWalk_sum (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((half_le_self (coupling_pos _ hg _)).trans
    (coupling_le _ hg _)) (sq_nonneg _)

theorem corr_eq (hg : 0 ≤ g) (r : ℝ) (x y : Site L) :
    2 * (lap L *ᵥ (fun z => corr g r z y)) x + g * sameSite x y * corr g r x y =
      coupling L g r * walk L (r^2) x y := by
  have he : g * sameSite x y * corr g r x y = coupling L g r * sameSite x y := by
    by_cases h : x = y
    · subst y
      rw [corr_site hg];simp [sameSite,coupling,div_eq_mul_inv]
    simp [sameSite,h]
  rw [he,show (fun z => corr g r z y) = (fun _ => 1) -
    (coupling L g r/2) • (fun z => potWalk (r^2) z y) from rfl,
    mulVec_sub,mulVec_smul,lap_zero,Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    potWalk_eq]
  ring

end Dilute
