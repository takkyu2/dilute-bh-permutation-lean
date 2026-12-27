module

public import Gas.RateLoss

/-!
# Positive removal energy after smoothing over a fixed fraction of the healing length
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def smoothing (h D : ℝ) := (h/D^24)^2

namespace Bulk
variable {g h D β : ℝ} {w : Landscape L}
variable (a : Bulk L (N+1) g β h D)
include a

theorem rate_cut (hw : ∀ x, 0 ≤ w x) (hx : Weak (g*rho L (N+1)) w)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ x, bodyRate N g β w x x) - blockSum (walk L t) (bodyRate N g β w) ≤
      D^32*(g*rho L (N+1)) * (t * meanK (N+1) g β w) +
      (g*rho L (N+1))/D^8 * (N+1:ℕ) := by
  have hd := a.d0
  have hh := blockSum_mono (walk_nonneg ht) (a.diff_rate hw hx)
  have h₁ : blockSum (walk L t) (fun _ _ => rho L (N+1)) = (N+1:ℕ) := by
    simp only [blockSum_eq,← sum_mul,walk_row,one_mul,sum_const,card_univ,nsmul_eq_mul]
    exact (mul_comm _ _).trans (rho_volume _ _)
  rw [blockSum_factor _ (spread (N+1) g β w) (fun _ _ => rho L (N+1)),h₁,block_spread] at hh
  unfold spreadRate at hh
  rw [block_diff] at hh
  have hr := a.u0
  linarith only [hh,mul_le_mul_of_nonneg_left (block_floor (N+1) g β w t)
    (by positivity : 0 ≤ D^32*(g*rho L (N+1))),
    mul_pos (div_pos hr (pow_pos hd 8)) a.count]

theorem positive_rate (hw : ∀ x, 0 ≤ w x) (hx : Weak (g*rho L (N+1)) w) :
    (g*rho L (N+1))*(N+1:ℕ)/D^5 ≤
      blockSum (walk L (smoothing h D)) (bodyRate N g β w) := by
  have hd := a.d0
  have hr := a.u0
  have hn := a.count
  have hk : meanK (N+1) g β w ≤ 4*(g*rho L (N+1))*(N+1:ℕ) :=
    (le_add_of_nonneg_right (mul_nonneg a.coupling.le
      (testAvg_nonneg (N+1) g a.warm.le w (@pairs L (N+1)) pairs_nonneg))).trans
      (a.energy le_rfl (by omega) hx)
  have hc := a.rate_cut hw hx (t:=smoothing h D) (sq_nonneg _)
  have ht : D^32*(g*rho L (N+1)) * (smoothing h D * meanK (N+1) g β w) ≤
      4*(g*rho L (N+1))*(N+1:ℕ)/D^16 := by
    unfold smoothing
    field_simp
    linarith only [hk,congrArg (· * meanK (N+1) g β w) a.identity]
  have he : (g*rho L (N+1))*(N+1:ℕ)/D^5 +
      (4*(g*rho L (N+1))*(N+1:ℕ)/D^16 + (g*rho L (N+1))/D^8 * (N+1:ℕ)) ≤
      (g/D^4)*(rho L (N+1)*(N+1:ℕ))/2 := by
    have hg := a.coupling
    have hp := a.ρ
    field_simp
    linarith only [a.grow (by decide : 8 ≤ 11),one_le_pow₀ (n:=11) a.d1,
      mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^11)]
  linarith only [hc,ht,he,a.rate_floor hw]

end Bulk

end Dilute
