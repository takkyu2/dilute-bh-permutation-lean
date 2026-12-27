module

public import Gas.CapPowers

/-!
# A double exponential majorant with explicit powers
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Cap
open Control
variable {H D t : ℝ}

theorem value_le (hH : 2 ≤ H) (he : Real.exp H ≤ t) : value H ≤ t^40 := by
  have ht := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp H).trans he)
  have h2 := hH.trans ht
  have hp : 0 < H := by linarith
  have hr : R H ≤ t^9 := by
    have hr' : R H = 1 + H^4*(Real.exp H)^4 := by
      rw [R,floorWeight,Real.exp_neg,show Real.exp (4*H) = (Real.exp H)^4 by
        simpa using Real.exp_nat_mul H 4]
      field_simp
    rw [hr']
    exact add h2 (base (one_le_two.trans h2))
      (mul h2 (power h2 (base ht) hp.le 4 (d:=4) le_rfl)
        (power h2 (base he) (Real.exp_pos _).le 4 (d:=4) le_rfl) (by positivity)
        (d:=8) le_rfl) le_rfl
  have h4 : 4 ≤ t^2 := by nlinarith
  have hR := rpos hp
  have hg : G H ≤ t^22 :=
    add h2 hr (mul h2
      (mul h2 h4 (power h2 hr hR.le 2 (d:=18) le_rfl) (by norm_num) (d:=20) le_rfl)
      (base ht) (by positivity) (d:=21) le_rfl) le_rfl
  have hrg := mul h2 hr hg hR.le (d:=31) le_rfl
  exact add h2 (add h2 (add h2 hrg hg (d:=32) le_rfl) hr (d:=33) le_rfl)
    (base (one_le_two.trans h2)) (by decide)

def envelope (D : ℝ) := (Real.exp ((Real.exp (D^37))^40))^40

theorem bounds (hd : 4096 ≤ D) :
    D ≤ envelope D ∧ slopeConst D ≤ envelope D ∧ lossFactor D ≤ envelope D ∧
    (envelope D)^5 ≤ Real.exp (Real.exp (D^38)) := by
  let t := Real.exp (D^37)
  obtain ⟨ht,hD,hx⟩ := exp_power hd
  obtain ⟨hH,hL⟩ := clock_bounds hd ht le_rfl hD hx
  have hl : t ≤ t^40 := le_self_pow₀ (by unfold t;linarith) (by decide)
  have hle : t^40 ≤ Real.exp (t^40) := le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)
  have ht' := ht.trans (hl.trans hle)
  have hE : t^40 ≤ envelope D :=
    hle.trans (le_self_pow₀ (by unfold t at *; linarith : 1 ≤ Real.exp (t^40)) (by decide))
  refine ⟨(hD.trans hl).trans hE,value_le (ceiling_ge D 7) (Real.exp_le_exp.mpr hH),hL.trans hE,?_⟩
  unfold envelope
  rw [← pow_mul,← Real.exp_nat_mul,Real.exp_le_exp,pow_succ D 37]
  apply le_trans _ (show t^41 ≤ Real.exp (D^37 * D) by
    rw [show t^41 = Real.exp (41*D^37) by simpa [t] using (Real.exp_nat_mul (D^37) 41).symm,
      Real.exp_le_exp]
    exact (mul_comm (41:ℝ) (D^37)).le.trans (mul_le_mul_of_nonneg_left
      (by linarith : (41:ℝ) ≤ D) (by positivity)))
  rw [pow_succ t 40,mul_comm (t^40)]
  exact mul_le_mul_of_nonneg_right (by norm_num;unfold t;linarith) (by positivity)

end Cap

end Dilute
