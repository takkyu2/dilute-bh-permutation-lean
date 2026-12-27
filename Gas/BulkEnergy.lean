module

public import Gas.Bulk

/-!
# Uniform canonical energy on the upper half of the particle sectors
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem count_lower (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (w : Landscape L) {v : Landscape L} {a : ℝ} (hv : ∀ x, a ≤ v x) :
    a*N ≤ testAvg (N := N) g β w (countW v) := by
  have hh (m : Fock L N) : a*N ≤ countW v m := by
    apply le_trans _ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hv x)
      (Nat.cast_nonneg (occ m x)))
    rw [← mul_sum,← Nat.cast_sum,occupation_sum]
  rw [testAvg_diag]
  apply le_trans _ (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hh m) (Gibbs_pos_diag g hβ w m))
  rw [← sum_mul]
  change _ ≤ (Gibbs (extH N g w) β).trace * _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul]

def Weak (u : ℝ) (w : Landscape L) := ∀ x, |w x| ≤ u

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


theorem entropy_window : (h/D)^2 ≤ β/8 := by
  have hd := a.d0
  have ht := a.warm
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num),sq D]
  linarith only [a.time,mul_le_mul_of_nonneg_left a.big (mul_pos hd ht).le,
    mul_pos hd ht]

theorem entropy_cost : 7/2 * volume L / (h/D)^3 / β ≤ g*rho L N * N / 4 := by
  have hd := a.d0
  have hp := a.hp
  have ht := a.warm
  have hv := volume_pos L
  have hx : 14*D^4 ≤ cellMass L N h := by
    apply le_trans _ (a.bsize (by decide : 5 ≤ 499))
    rw [pow_succ' D 4];exact mul_le_mul_of_nonneg_right (by linarith only [a.big]) (by positivity)
  have he := (mul_le_mul_of_nonneg_left a.scaled (show 0 ≤ 14*D^3 by positivity))
  have he' : 14*D^3 ≤ cellMass L N h*(β*(g*rho L N)) := by
    linarith only [he,mul_le_mul_of_nonneg_right hx (mul_pos ht a.u0).le]
  have hh := mul_le_mul_of_nonneg_right he' hv.le
  unfold cellMass at hh
  field_simp
  linarith only [hh,congrArg (fun x => x*(h^3*(β*(g*rho L N)))) (rho_volume L N)]

variable {j : ℕ} {w : Landscape L}

theorem free_below (hj : j ≤ N) (hw : Weak (g*rho L N) w) :
    -(2*(g*rho L N)*N) ≤ pot (extH j g w) β := by
  have hh := ext_energy j g a.warm (div_pos a.hp a.d0) a.entropy_window w
  have he := count_lower j g a.warm.le w (fun x => (abs_le.mp (hw x)).1)
  linarith only [hh,he,a.entropy_cost,meanK_nonneg j g β w,
    mul_nonneg a.coupling.le (testAvg_nonneg j g a.warm.le w (@pairs L j) pairs_nonneg),
    mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hj) a.u0.le,
    mul_pos a.u0 a.count]

theorem free_above (hj : j ≤ N) (hw : Weak (g*rho L N) w) :
    pot (extH j g w) β ≤ 3/2*(g*rho L N)*j := by
  have hr : rho L j ≤ rho L N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (volume_pos _).le
  have he : ∑ x, w x ≤ volume L*(g*rho L N) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,volume] using
      sum_le_sum (s := univ) fun x _ => (abs_le.mp (hw x)).2
  have hg := a.coupling
  have hp := volume_pos L
  have hrj : 0 ≤ rho L j := div_nonneg (Nat.cast_nonneg _) hp.le
  linarith only [ext_trial j g a.warm w,trial_le L j hg.le,
    mul_le_mul_of_nonneg_left he hrj,mul_le_mul_of_nonneg_left hr (show 0 ≤ g*(j:ℝ) by positivity),
    congrArg (fun x => x*(g*rho L N)) (rho_volume L j)]

theorem energy (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w) :
    meanK j g β w + g*testAvg g β w (@pairs L j) ≤ 4*(g*rho L N)*j := by
  have he := count_lower j g a.warm.le w (fun x => (abs_le.mp (hw x)).1)
  have hh := ext_energy j g a.warm (div_pos a.hp a.d0) a.entropy_window w
  have hn : (N:ℝ) ≤ 2*j := by exact_mod_cast hj'
  linarith only [he,hh,a.free_above hj hw,a.entropy_cost,
    mul_le_mul_of_nonneg_left hn a.u0.le,mul_nonneg a.u0.le (Nat.cast_nonneg (α:=ℝ) j),
    mul_nonneg a.coupling.le (testAvg_nonneg j g a.warm.le w (@pairs L j) pairs_nonneg)]

end Bulk

end Dilute
