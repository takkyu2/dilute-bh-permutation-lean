module

public import Gas.ShortTest

/-!
# Uniform removal of the smoothing error in the dilute thermodynamic limit
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {r : Run} {D : ℝ}

def fineLoss (r : Run) (D : ℝ) (i : ℕ) := lossFactor D / side (r.L i)^7
def slopeConst (D : ℝ) := slopeBound D 7

theorem slopeConst_pos (D : ℝ) : 0 < slopeConst D :=
  zero_lt_one.trans_le (Control.value_one (zero_lt_two.trans_le (ceiling_ge D 7)))

theorem per_limit : Tendsto perCycle atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop 1

def limitExpense (D : ℝ) (K : ℕ) :=
  16*slopeConst D * (perCycle K * (2*slopeConst D))

theorem limitExpense_zero (D : ℝ) : Tendsto (limitExpense D) atTop (𝓝 0) := by
  unfold limitExpense
  simpa only [zero_mul,mul_zero] using
    (per_limit.mul_const (2*slopeConst D)).const_mul (16*slopeConst D)

namespace Dilution
variable (a : Dilution r D)
include a

theorem smooth : ∀ᶠ i in atTop, ∃ G, Smooth (r.N i) (r.F i) G (slopeConst D) (fineLoss r D i) := by
  filter_upwards [a.scale,a.side_limit.eventually (eventually_ge_atTop (2*D^4))] with i h hl
  exact h.smooth hl 7

theorem loss_limits :
    Tendsto (fun i => r.N i * fineLoss r D i) atTop (𝓝 0) ∧
    Tendsto (fun i => r.N i * (r.N i * fineLoss r D i)) atTop (𝓝 0) := by
  have hp := loss_pos a.pos
  have hlo (i) : 0 ≤ fineLoss r D i := by have := side_pos (r.L i);unfold fineLoss;positivity
  have hm : ∀ᶠ i in atTop, r.N i * (r.N i * fineLoss r D i) ≤
      4*lossFactor D / side (r.L i) := by
    filter_upwards [a.population] with i h
    rw [rho,div_le_iff₀ (volume_pos _),vol] at h
    have hs := side_pos (r.L i)
    refine (mul_le_mul h (mul_le_mul_of_nonneg_right h (hlo i))
      (mul_nonneg (Nat.cast_nonneg _) (hlo i)) (by positivity)).trans_eq ?_
    unfold fineLoss
    field_simp
    norm_num
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (a.side_limit.const_div_atTop (4*lossFactor D))
    (Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg (r.N i))
      (mul_nonneg (Nat.cast_nonneg (r.N i)) (hlo i))) hm
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (hlo i)) ?_,h2⟩
  filter_upwards [a.n_limit.eventually (eventually_ge_atTop 1)] with i hi
  exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (hlo i)) hi

theorem expense_limit (K : ℕ) :
    Tendsto (fun i => expense (r.N i) K (slopeConst D) (fineLoss r D i))
      atTop (𝓝 (limitExpense D K)) := by
  obtain ⟨h1,h2⟩ := a.loss_limits
  let A := slopeConst D
  have h := ((((h1.const_add (2*A)).const_mul (perCycle K)).add
    (a.n_limit.const_div_atTop 4)).const_mul (16*A)).add (h2.const_mul (16*A))
  simpa only [expense,A,limitExpense,add_zero,mul_zero,mul_assoc] using h

end Dilution

end Dilute
