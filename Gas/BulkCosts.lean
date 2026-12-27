module

public import Gas.BulkEnergy
public import Gas.BulkQuad

/-!
# Translated insertion cost at a dyadic fraction of the healing length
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


theorem volume_id : volume L = g*h^2*N := by
  linarith only [congrArg (· * volume L) a.identity,
    congrArg (fun t => g*h^2*t) (rho_volume L N)]

theorem grain {n : ℕ} (hl : h ≤ 2*D*(n:ℝ)) : D^100 ≤ (n:ℝ)^3 * rho L N := by
  have hd := a.d0
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.hp.le hl 3) a.ρ.le
  have he := a.bsize (by decide : 104 ≤ 499)
  unfold cellMass at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*D^3)
  linarith only [he,hh,mul_le_mul_of_nonneg_right a.big (show 0 ≤ D^103 by positivity),
    show 0 ≤ D^103 by positivity]

theorem wall {j n : ℕ} (hj : N ≤ 2*j) (hl : h ≤ 2*D*(n:ℝ)) :
    6*(n:ℝ)^2 * volume L ≤ D^6 * ((n:ℝ)^6 * (g*rho L N*j)) := by
  have hd := a.d0
  have hg := a.coupling
  have hp := a.hp
  have hn : (N:ℝ) ≤ 2*j := by exact_mod_cast hj
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hl 4)
    (show 0 ≤ (n:ℝ)^2*g*j by positivity)
  rw [a.volume_id]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [he,congrArg (fun t => D^6*(n:ℝ)^6*j*t) a.identity,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)^2*g*h^4 by positivity),
    mul_le_mul_of_nonneg_right a.bounded (show 0 ≤ D^4*(n:ℝ)^6*j by positivity),
    mul_le_mul_of_nonneg_right a.big (show 0 ≤ D^5*(n:ℝ)^6*j by positivity),
    show 0 ≤ D^5*(n:ℝ)^6*j by positivity]

theorem grain_cost (j : ℕ) {n : ℕ} (hl : h ≤ 2*D*(n:ℝ)) :
    (n:ℝ)^3*g*j ≤ (n:ℝ)^6*(g*rho L N*j) := by
  have he := (one_le_pow₀ a.d1).trans (a.grain hl)
  have hg := a.coupling
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)^3*g*j by positivity)]

variable {j : ℕ} {w : Landscape L}

theorem pair_sweep (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w)
    (hk : 2^k ≤ L+3) (hl : h ≤ 2*D*((2^k:ℕ):ℝ)) :
    g * sweep (2^k) (moment j g β w) ≤
      18*D^4 * (((2^k:ℕ):ℝ)^6 * (g*rho L N*j)) := by
  have hd := a.d0
  have hm := sweep_quad j hk (a.quad j hk) β w
  have he := a.energy hj hj' hw
  have hg := a.grain_cost j hl
  generalize (2^k:ℕ) = n at hm hg ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/(2*D^4))
  rw [← mul_assoc,← mul_assoc (1/(2*D^4)),show (1:ℝ)/(2*D^4)*(18*D^4) = 9 by field_simp;norm_num]
  linarith only [hm,hg,mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)^6 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ)^6 by positivity) (meanK_nonneg j g β w)]

theorem insertion_cost (hj : j ≤ N) (hj' : N ≤ 2*j) (hw : Weak (g*rho L N) w)
    (hk : 2^k ≤ L+3) (hl : h ≤ 2*D*((2^k:ℕ):ℝ)) :
    sweep (2^k) (oneCost j g β w) ≤
      D^7 * (((2^k:ℕ):ℝ)^6 * (g*rho L N*j)) +
        (g*rho L N) * sweep (2^k) (offer j g β w) := by
  have hn : 0 < j := by have ht : 0 < N := Nat.cast_pos.mp a.count;omega
  have hc := sweep_cost hn a.coupling.le a.warm.le w (fun x => (abs_le.mp (hw x)).2)
    (by positivity) hk
  have hm := a.pair_sweep hj hj' hw hk hl
  have hf := a.wall hj' hl
  have hg := a.grain_cost j hl
  generalize (2^k:ℕ) = n at hc hm hf hg ⊢
  have ht : 4+9*D^4+D^6+2 ≤ D^7 := by
    have hd := a.d0
    linarith only [a.grow (by decide : 4 ≤ 6),one_le_pow₀ (n:=6) a.d1,
      mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^6)]
  have hr := a.u0
  linarith only [hc,hm,hf,hg,mul_le_mul_of_nonneg_left (a.energy hj hj' hw)
    (by positivity : 0 ≤ (n:ℝ)^6),mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ (n:ℝ)^6 * (g*rho L N*j))]

end Bulk

end Dilute
