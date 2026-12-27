module

public import Gas.Trials

/-!
# Finite event weights and the subexponential volume factor
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev Stat (Ω : Type) := (Ω → ℝ) →ₗ[ℝ] ℝ

def flag (p : Prop) := if p then (1:ℝ) else 0

theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag;split <;> norm_num
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag;split <;> norm_num
theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag,hp,h hp]
  simpa [flag,hp] using flag_nn q

def Stat.onEvent {Ω : Type} (E : Stat Ω) (p : Ω → Prop) := E (fun w => flag (p w))

namespace Stat
variable {Ω : Type} (E : Stat Ω) (h : Monotone E)
include h

theorem event_le {p q : Ω → Prop} (hp : ∀ w, p w → q w) :
    E.onEvent p ≤ E.onEvent q := h fun i => flag_mono (hp i)

theorem event_or (p q : Ω → Prop) :
    E.onEvent (fun w => p w ∨ q w) ≤ E.onEvent p + E.onEvent q := by
  unfold onEvent
  rw [← map_add]
  apply h
  intro i
  simp only [Pi.add_apply,flag]
  split_ifs <;> norm_num; tauto

theorem event_cover {ι : Type} (I : Finset ι) (p : ι → Ω → Prop) (q : Ω → Prop)
    (hq : ∀ w, q w → ∃ i ∈ I, p i w) :
    E.onEvent q ≤ ∑ i ∈ I, E.onEvent (p i) := by
  unfold onEvent
  rw [← map_sum]
  apply h
  intro w
  simp only [Finset.sum_apply]
  by_cases hw : q w
  · obtain ⟨i,hi,hh⟩ := hq w hw
    exact le_trans (flag_mono (fun _ => hh)) (single_le_sum (f:=fun j => flag (p j w))
      (fun _ _ => flag_nn _) hi)
  rw [show flag (q w) = 0 by simp [flag,hw]]
  exact sum_nonneg fun _ _ => flag_nn _

theorem event_exp (p : Ω → Prop) (f : Ω → ℝ) (t : ℝ) (he : ∀ w, p w → t ≤ f w) :
    Real.exp t * E.onEvent p ≤ E (fun w => Real.exp (f w)) := by
  rw [onEvent,← smul_eq_mul,← map_smul]
  apply h
  intro w
  rw [Pi.smul_apply,smul_eq_mul,flag]
  split
  next hw => rw [mul_one];exact Real.exp_le_exp.mpr (he _ hw)
  rw [mul_zero];exact (Real.exp_pos _).le

end Stat

namespace Trial
variable {D : ℝ} (z : Trial D)

theorem positive : Monotone z.expectation := fun _ _ f => z.mono f
abbrev weightOf := Stat.onEvent z.expectation
abbrev countFactor := 6*((z.N:ℝ)+1)

theorem side_one : 1 ≤ side z.L := by unfold side;linarith [Nat.cast_nonneg (α:=ℝ) z.L]

theorem count_le : z.countFactor ≤ 18*side z.L^3 := by
  have h := mul_le_mul_of_nonneg_right z.density (volume_pos z.L).le
  rw [rho_volume,vol] at h
  unfold countFactor
  linarith only [h,one_le_pow₀ (n:=3) z.side_one]

theorem room {b : ℝ} (hb : 0 < b) (C : ℝ) (k : ℕ) :
    ∀ᶠ z in experiments D, C * side z.L^k ≤ Real.exp (b*z.loadB) := by
  have h1 := (load_grows D).eventually (eventually_ge_atTop (2*C/b))
  have h2 := ((logarithm D).const_mul (k:ℝ)).eventually
    (eventually_lt_nhds (show (k:ℝ)*0 < b/2 by linarith))
  filter_upwards [h1,h2] with w h1 h2
  rw [div_le_iff₀ hb] at h1
  rw [← mul_div_assoc,div_lt_iff₀ w.Jpos] at h2
  have hl : (side w.L)^k ≤ Real.exp (b/2*w.loadB) := by
    conv_lhs => rw [← Real.exp_log (side_pos w.L),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr h2.le
  exact (mul_le_mul (show C ≤ Real.exp (b/2*w.loadB) from by
    linarith only [h1,Real.add_one_le_exp (b/2*w.loadB)]) hl
    (pow_nonneg (side_pos _).le k) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add];congr 1;ring)

theorem small_prefactor {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z in experiments D, z.countFactor ≤ Real.exp (b*z.loadB) :=
  (room hb 18 3).mono fun z he => z.count_le.trans he

end Trial

end Dilute
