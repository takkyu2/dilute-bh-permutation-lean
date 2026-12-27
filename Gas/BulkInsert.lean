module

public import Gas.BulkCosts

/-!
# A uniform chemical-potential upper bound without a logarithmic loss
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


variable {j n : ℕ} {w : Landscape L}

theorem insertion_gain (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w)
    (hl : n ≤ L+3) (hn : (n:ℝ)*D ≤ h) : ((n:ℝ)^6*j)/2 ≤ sweep n (offer j g β w) := by
  have hr := a.u0
  have hx := a.energy hj hj' hw
  have he : 6*(n:ℝ)^2*meanK j g β w ≤ j/2 := by
    have hd : 48 ≤ D^2 := le_trans (by linarith only [a.big] : 48 ≤ D) (a.d_le (by decide))
    have ht : 48*(n:ℝ)^2 ≤ h^2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
        ((mul_pow _ _ 2).symm.le.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) a.d0.le) hn 2))
    linarith only [mul_le_mul_of_nonneg_right ht (meanK_nonneg j g β w),
      mul_le_mul_of_nonneg_left hx (sq_nonneg h),
      mul_nonneg (sq_nonneg h) (mul_nonneg a.coupling.le
        (testAvg_nonneg j g a.warm.le w (@pairs L j) pairs_nonneg)),
      congrArg (· * (j:ℝ)) a.identity]
  apply le_trans _ (sweep_offer j g β w hl)
  have hv := volume_pos L
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^6),
    show 0 ≤ (n:ℝ)^3*volume L by positivity]

theorem insert (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w) :
    increment j g β w ≤ D^12*(g*rho L N) := by
  obtain ⟨k,hk,hl,hn⟩ := a.dyadic
  let X := ((2^k:ℕ):ℝ)^6 * j
  let M := sweep (2^k) (offer j g β w)
  have hn' : 1 ≤ j := by have ht : 0 < N := Nat.cast_pos.mp a.count;omega
  have hp : 0 < X := by unfold X;positivity
  have hm : X/2 ≤ M := a.insertion_gain hj hj' hw hk hn
  have hm' : 0 < M := by linarith
  have he := a.insertion_cost hj hj' hw hk hl
  have hi := insertion j (2^k) g a.warm w
  have hr := (sweep_coh (j+1) g β w hk).2
  have ht : ((2^k:ℕ):ℝ)^6 * ((j+1:ℕ):ℝ) ≤ 2*X := by
    unfold X
    rw [Nat.cast_add_one,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [show (1:ℝ) ≤ j by exact_mod_cast hn']) (by positivity)
  have hd := a.d0
  have hc : 2*D^7+1+4*D ≤ D^12 := by
    linarith only [a.d1,a.d_le (by decide : 7 ≠ 0),a.grow (by decide : 8 ≤ 12),
      mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^7)]
  have hb := a.warm
  have hw' := a.u0
  have hg' := a.coupling
  have hρ := a.ρ
  apply le_of_mul_le_mul_left _ (mul_pos hb hm')
  unfold X M at *
  linarith only [hi,hr,ht,hm,hm',mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ β*D^7*(g*rho L N)),
    mul_le_mul_of_nonneg_right a.scaled hm'.le,
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ β*sweep (2^k) (offer j g β w)*(g*rho L N))]

end Bulk

end Dilute
