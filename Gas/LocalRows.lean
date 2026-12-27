module

public import Gas.HeatDemand
public import Gas.BulkRate

/-!
# Averaged one-body entries when the packet is depleted
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem row_gram (N : ℕ) (g β : ℝ) (w : Landscape L) {C : ℝ} (hc : 0 < C)
    (x y : Site L) :
    oneBody N g β w x y ≤ C*occupationMean N g β w x + occupationMean N g β w y/C := by
  obtain ⟨ι,inst,v,hv⟩ := oneBody_gram N g β w
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  simp only [occupationMean,hv,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  linarith only [sq_nonneg (C*v x k - v y k),sq_nonneg (C*v x k),sq_nonneg (v y k)]

namespace Bulk
variable {g h D β : ℝ} {w p : Landscape L}
variable (a : Bulk L N g β h D)
include a

theorem small_row (hw : Weak (g*rho L N) w) (_hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hx : localMean N g β w p ≤ rho L N/D^450) :
    ∃ b : Landscape L, (∀ x y, oneBody N g β w x y ≤ b x) ∧
      ∑ x, p x * b x ≤ rho L N/D^180 := by
  have hd := a.d0
  have hr := a.ρ
  let b (x : Site L) := D^200 * occupationMean N g β w x + (D^17*rho L N)/D^200
  refine ⟨b,fun x y => (row_gram N g β w (by positivity : 0 < D^200) x y).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (a.density le_rfl (by omega) hw y) (by positivity))),?_⟩
  unfold b
  simp only [mul_add,mul_left_comm (p _) (D^200),sum_add_distrib,← sum_mul,← mul_sum,hs,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (pow_nonneg hd.le 200)) le_rfl).trans ?_
  field_simp
  linarith only [a.grow (by decide : 67 ≤ 69),one_le_pow₀ (n:=69) a.d1,
    mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^69)]

end Bulk

end Dilute
