module

public import Gas.RateTools

/-!
# A uniform lower bound on the energy released by removing a particle
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem cube_total (f : Landscape L) {n : ℕ} (hn : n ≤ L+3) :
    ∑ x, cubeSum n f x = n^3*∑ x, f x := by
  unfold cubeSum
  rw [sum_comm]
  simp only [show ∀ y, ∑ x, f (y+x) = ∑ x, f x from fun y => Equiv.sum_comp (Equiv.addLeft y) f,
    sum_const,nsmul_eq_mul,cube_card hn,Nat.cast_pow]

namespace Bulk
variable {g h D β : ℝ} {w : Landscape L}
variable (a : Bulk L N g β h D)
include a

theorem site_floor (w : Landscape L) :
    (g/D^4)*(rho L N*N)/2 ≤ ∑ x, siteCost N g β w x := by
  obtain ⟨k,hk,hl,_⟩ := a.dyadic
  let n := 2^k
  let r := (n:ℝ)^3*rho L N
  have hu : 4 ≤ r := (le_trans (by linarith only [a.big] : 4 ≤ D)
    (a.d_le (by decide : 100 ≠ 0))).trans (a.grain hl)
  have hp : 0 < (n:ℝ) := by unfold n; positivity
  have hr := a.compare_coupling.1
  have hn := a.count
  have hv := volume_pos L
  have hh := sum_le_sum (s := univ) fun x _ => a.local_tangent N hk w x r
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum,cube_total _ hk,
    occupationMean_sum,sum_const,nsmul_eq_mul,card_univ,← mul_sum,cube_total _ hk] at hh
  have hid : r*volume L = (n:ℝ)^3 * N := by unfold r;rw [mul_assoc,rho_volume]
  change g/D^4 * (999999/1000000 * (2*r*((n:ℝ)^3*N) - volume L*r^2) -
    (n:ℝ)^3*N) ≤ (n:ℝ)^3*((n:ℝ)^3*∑ x, siteCost N g β w x) at hh
  have he := congrArg (fun t => (g/D^4)*r*t) hid
  have ht := mul_le_mul_of_nonneg_right hu (mul_pos hr (mul_pos (pow_pos hp 3) hn)).le
  apply le_of_mul_le_mul_left _ (pow_pos hp 6)
  unfold r at *
  linarith only [he,hh,ht,mul_pos hr (mul_pos (pow_pos hp 3) hn)]

end Bulk

namespace Bulk
variable {g h D β : ℝ} {w : Landscape L}
variable (a : Bulk L (N+1) g β h D)
include a

theorem rate_floor (hw : ∀ x, 0 ≤ w x) :
    (g/D^4)*(rho L (N+1)*(N+1:ℕ))/2 ≤ ∑ x, bodyRate N g β w x x := by
  apply (a.site_floor w).trans
  simp only [bodyRate,siteCost_eq,sum_add_distrib,← sum_div,lap_vanish,zero_div,zero_add]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (hw x)
    (occupationMean_pos _ _ a.warm.le _ _))

theorem three : 3 ≤ N := by
  have hh : (4:ℝ) ≤ (N+1:ℕ) :=
    (le_trans (by linarith only [a.big] : 4 ≤ D) (a.d_le (by decide : 1 ≠ 0))).trans
      (a.nsize (by decide))
  have hn : 4 ≤ N+1 := by exact_mod_cast hh
  omega

end Bulk

end Dilute
