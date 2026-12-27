module

public import Gas.BulkStep
public import Gas.BulkInsert

/-!
# Pointwise control in weak fields at any fixed temperature ratio
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem shrink_step (k N : ℕ) {ρ : ℝ} (hp : 0 < ρ) :
    10095/10000*ρ + (10096/10000*ρ + N/(k+1:ℝ)^4)/10^5 ≤
    10096/10000*ρ + N/((k:ℝ)+1+1)^4 := by
  have hh : (N:ℝ)/(k+1:ℝ)^4 / 10^5 ≤ N/((k:ℝ)+1+1)^4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (show (k:ℝ)+1+1 ≤ 2*(k+1:ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) k]) 4
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N),
      show (0:ℝ) ≤ N*(k+1:ℝ)^4 by positivity]
  linarith only [hp,hh]


variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


variable {j : ℕ} {w : Landscape L}

theorem step (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w) {M : ℝ}
    (hm : ∀ y, occupationMean j g β w y ≤ M) (x : Site L) :
    occupationMean (j+1) g β w x ≤ 10095/10000*(D^16*rho L N) + M/10^5 := by
  let r := h/D^6
  let z := D^16*rho L N
  have hd := a.d0
  have hr := a.ρ
  have hg := a.coupling
  have ht := a.warm
  have hl : 400 ≤ r := by
    rw [show r = h/D^6 from rfl,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [a.big] : 400 ≤ D)
      (by positivity : 0 ≤ D^6)).trans ((pow_succ' D 6).symm.le.trans (a.large (by decide)))
  have hf : r ≤ side L := (div_le_self a.hp.le (one_le_pow₀ a.d1)).trans a.fits
  have hs : 10^12 ≤ z*r^3 := by
    have he : (10:ℝ)^12 ≤ D^2 := by nlinarith only [a.big]
    have he' := a.bsize (by decide : 4 ≤ 499)
    unfold cellMass at he'
    unfold z r
    field_simp
    linarith only [he',mul_le_mul_of_nonneg_right he (sq_nonneg D)]
  have hz : 0 < z := by unfold z;positivity
  have hid : (g/D^4)*z = D^12*(g*rho L N) := by unfold z;field_simp
  have hi : (g/D^4)*z*r^2 = 1 := by rw [hid];unfold r; field_simp;linarith only [a.identity]
  refine a.density_step hl hf hz hs hi ?_ w ?_ ?_ hm x
  · rw [hid]
    linarith only [a.scaled,mul_le_mul_of_nonneg_left a.scaled
      (by positivity : 0 ≤ D^11),a.d_le (by decide : 11 ≠ 0),a.big]
  · intro y
    rw [hid]
    linarith only [(abs_le.mp (hw y)).1,mul_le_mul_of_nonneg_right
      (a.big.trans (a.d_le (by decide : 12 ≠ 0))) a.u0.le,a.u0]
  rw [hid]
  linarith only [a.insert hj hj' hw,show 0 < D^12*(g*rho L N) by positivity]

theorem density_iter (hj : N ≤ 2*j) (k : ℕ) (hk : j+k ≤ N)
    (hw : Weak (g*rho L N) w) (x : Site L) :
    occupationMean (j+k) g β w x ≤ 10096/10000*(D^16*rho L N) + N/(k+1:ℝ)^4 := by
  have hr := a.ρ
  have hd := a.d0
  have hz : 0 < D^16*rho L N := by positivity
  induction k generalizing x with
  | zero =>
    have hh := single_le_sum (f := occupationMean (j+0) g β w)
      (fun y _ => occupationMean_pos _ _ a.warm.le _ y) (mem_univ x)
    rw [occupationMean_sum] at hh
    simp only [Nat.cast_zero,zero_add,one_pow,div_one]
    linarith only [hh,show ((j+0:ℕ):ℝ) ≤ N by exact_mod_cast hk,hz]
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (a.step (by omega) (by omega) hw (ih (by omega)) x).trans (shrink_step k N hz)

theorem density (hj : j ≤ N) (hj' : 3*N ≤ 4*j) (hw : Weak (g*rho L N) w) (x : Site L) :
    occupationMean j g β w x ≤ D^17*rho L N := by
  have hh := a.density_iter (by omega : N ≤ 2*(j-N/4)) (N/4) (by omega) hw x
  rw [Nat.sub_add_cancel (by omega : N/4 ≤ j)] at hh
  have hd := a.d0
  have hn := a.count
  have hr := a.ρ
  have hc : (N:ℝ) ≤ 4*(((N/4:ℕ):ℝ)+1) := by exact_mod_cast (by omega : N ≤ 4*(N/4+1))
  have he : 256 ≤ rho L N*(N:ℝ)^3 := by
    have hb : h ≤ D*(N:ℝ) := a.b_id.symm.le.trans (mul_le_mul a.bounded a.bn a.bpos.le hd.le)
    have ht := a.bsize (by decide : 4 ≤ 499)
    unfold cellMass at ht
    apply le_of_mul_le_mul_left _ (by positivity : 0 < D^3)
    linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.hp.le hb 3) hr.le,
      mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^3),pow_pos hd 3]
  have ht : (N:ℝ)/(((N/4:ℕ):ℝ)+1)^4 ≤ rho L N := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he hn.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hc 4) hr.le]
  linarith only [hh,ht,mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^16*rho L N),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=16) a.d1) hr.le,hr]

end Bulk

end Dilute
