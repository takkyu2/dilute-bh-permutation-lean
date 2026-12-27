module

public import Gas.Energy
public import BH.SmallBox
public import BH.Stopping

/-!
# Finite scales for the mesoscopic regime
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

/-- Here D controls g and h²/β. It need not control ℓ/h. -/
structure Bulk (L N : ℕ) (g β h D : ℝ) : Prop where
  big : 1000000 ≤ D
  coupling : 0 < g
  bounded : g ≤ D
  length : D^500 ≤ h
  side_bound : D^100*h ≤ side L
  identity : h^2*(g*rho L N) = 1
  time : h^2 ≤ D*β

def cellMass (L N : ℕ) (h : ℝ) := rho L N * h^3

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem d1 : 1 ≤ D := by linarith [a.big]

theorem d0 : 0 < D := zero_lt_one.trans_le a.d1

theorem grow {i j : ℕ} (hij : i ≤ j) : D^i ≤ D^j := pow_le_pow_right₀ a.d1 hij

theorem d_le {i : ℕ} (hi : i ≠ 0) : D ≤ D^i := le_self_pow₀ a.d1 hi

theorem large {i : ℕ} (hi : i ≤ 500) : D^i ≤ h := (a.grow hi).trans a.length

theorem h1 : D ≤ h := (a.d_le (by decide : 500 ≠ 0)).trans a.length
theorem hp : 0 < h := a.d0.trans_le a.h1

theorem wide {i : ℕ} (hi : i ≤ 100) : D^i*h ≤ side L :=
  (mul_le_mul_of_nonneg_right (a.grow hi) a.hp.le).trans a.side_bound

theorem fits : h ≤ side L := by simpa using a.wide (i:=0) (by decide)
theorem warm : 0 < β := pos_of_mul_pos_right ((pow_pos a.hp 2).trans_le a.time) a.d0.le
theorem u0 : 0 < g*rho L N := pos_of_mul_pos_right (by rw [a.identity];norm_num) (sq_nonneg h)
theorem ρ : 0 < rho L N := pos_of_mul_pos_right a.u0 a.coupling.le
theorem count : 0 < (N:ℝ) := (rho_volume L N) ▸ mul_pos a.ρ (volume_pos _)

theorem scaled : 1 ≤ β*(g*rho L N)*D := by
  linarith only [a.identity,mul_le_mul_of_nonneg_right a.time a.u0.le]

theorem b_id : g*cellMass L N h = h := by
  unfold cellMass
  linear_combination h * a.identity

theorem bpos : 0 < cellMass L N h := mul_pos a.ρ (pow_pos a.hp _)
theorem bsize {i : ℕ} (hi : i ≤ 499) : D^i ≤ cellMass L N h := by
  apply le_of_mul_le_mul_right _ a.d0
  rw [← pow_succ,mul_comm (cellMass _ _ _)]
  exact (a.large (by omega)).trans (a.b_id.symm.le.trans
    (mul_le_mul_of_nonneg_right a.bounded a.bpos.le))

theorem bn : cellMass L N h ≤ N := by
  rw [← rho_volume L N,vol]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.hp.le a.fits _) a.ρ.le

theorem nsize {i : ℕ} (hi : i ≤ 499) : D^i ≤ (N:ℝ) := (a.bsize hi).trans a.bn

theorem small_g : g/D^4 ≤ 1/2^26 := by
  have hd := a.d0
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h3 : 2^26 ≤ D^3 := (by norm_num : (2:ℝ)^26 ≤ 1000000^3).trans
    (pow_le_pow_left₀ (by norm_num) a.big _)
  rw [pow_succ' D 3]
  exact mul_le_mul a.bounded h3 (by positivity) hd.le

theorem dyadic : ∃ k : ℕ, 2^k ≤ L+3 ∧ h ≤ 2*D*((2^k:ℕ):ℝ) ∧ ((2^k:ℕ):ℝ)*D ≤ h := by
  have hp := a.d0
  obtain ⟨k,hk,hn⟩ := exists_nat_pow_near ((le_div_iff₀ hp).mpr (by simpa using a.h1))
    (by norm_num : (1:ℝ) < 2)
  rw [pow_succ,div_lt_iff₀ hp] at hn
  rw [le_div_iff₀ hp] at hk
  have hl : (2:ℝ)^k ≤ side L :=
    (le_mul_of_one_le_right (by positivity) a.d1).trans (hk.trans a.fits)
  refine ⟨k,?_,?_,?_⟩
  · unfold side at hl;exact_mod_cast hl
  · push_cast;linarith
  push_cast;exact hk

end Bulk

end Dilute
