module

public import Gas.RateFloor

/-!
# Thermal price of smoothing the removal energy
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Bulk
variable {g h D β : ℝ} {w : Landscape L}
variable (a : Bulk L (N+1) g β h D)
include a

theorem reverse_site (hw : ∀ x, 0 ≤ w x) (hx : Weak (g*rho L (N+1)) w) (x : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β ((h/D)^2) ≤
      2*D^17*rho L (N+1) := by
  have ht : (h/D)^2 ≤ β := by linarith only [a.entropy_window,a.warm]
  have hn := a.three
  have hd := a.d0
  have hh := a.hp
  have hr := a.ρ
  have he := reverse_bound (ω := 0) a.coupling.le w (fun z => by rw [neg_zero];exact hw z)
    (sq_nonneg _) ht (a.density (Nat.le_succ N) (by omega) hx) x
  rw [zero_mul,Real.exp_zero,one_mul] at he
  have hl : 400 ≤ h/D := (le_div_iff₀ hd).mpr (by
    linarith only [a.large (by decide : 2 ≤ 500),mul_le_mul_of_nonneg_right a.big hd.le,hd])
  have hf : h/D ≤ side L := (div_le_self hh.le a.d1).trans a.fits
  have hs : 10^12 ≤ rho L (N+1)*(h/D)^3 := by
    have hb := a.bsize (by decide : 5 ≤ 499)
    have ht' : (10:ℝ)^12 ≤ D^2 := by nlinarith only [a.big]
    unfold cellMass at hb
    field_simp
    linarith only [hb,mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ D^3)]
  linarith only [he,return_fine hl hf hr hs x,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=17) a.d1) hr.le]

theorem spread_exp (hx : Weak (g*rho L (N+1)) w) :
    Real.exp (β*increment N g β w - (β-(h/D)^2)*(D^32*(g*rho L (N+1)))) ≤ 1/D^30 := by
  have hd := a.d0
  have hβ := a.warm
  have hn := a.three
  have hr := a.u0
  have he := a.insert (Nat.le_succ N) (by omega) hx
  rw [← neg_neg (β*_ - _),Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (Real.add_one_le_exp _)
  have hc : D^12+D^31 ≤ 7/8*D^32 := by
    linarith only [a.grow (by decide : 12 ≤ 31),mul_le_mul_of_nonneg_right a.big
      (by positivity : 0 ≤ D^31),pow_pos hd 31]
  linarith only [mul_le_mul_of_nonneg_left he hβ.le,
    mul_le_mul_of_nonneg_right a.scaled (by positivity : 0 ≤ D^30),
    mul_le_mul_of_nonneg_right a.entropy_window (mul_pos (pow_pos hd 32) hr).le,
    mul_le_mul_of_nonneg_right hc (mul_pos hβ hr).le]

theorem diff_rate (hw : ∀ x, 0 ≤ w x) (hx : Weak (g*rho L (N+1)) w) (x y : Site L) :
    spreadRate N g β w x y ≤
      D^32*(g*rho L (N+1))*spread (N+1) g β w x y +
      (g*rho L (N+1))/D^8 * rho L (N+1) := by
  let r := (h/D)^2
  let u := g*rho L (N+1)
  have ht : r < β := by unfold r;linarith only [a.entropy_window,a.warm]
  have hr := a.ρ
  have hd := a.d0
  have hi := a.spread_exp hx
  have hh := (reverse_diff N g w (show 0 ≤ r by unfold r;positivity) ht.le x y).trans
    (add_le_add (a.reverse_site hw hx x) (a.reverse_site hw hx y))
  have hk := removal_difference N g a.warm w r (D^32*u) x y
  have hc := hk.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  have hy := hc.trans (mul_le_mul_of_nonneg_right hi (by positivity))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  rw [mul_add]
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine hy.trans ?_
  have ht' : 1/2 ≤ (β-r)*(g*rho L (N+1))*D := by
    unfold r
    linarith only [a.scaled,mul_le_mul_of_nonneg_right a.entropy_window (mul_pos a.u0 hd).le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ D^4),
    a.d_le (by decide : 4 ≠ 0),a.big]

end Bulk

end Dilute
