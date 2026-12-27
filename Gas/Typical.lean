module

public import Gas.TrialTail

/-!
# Simultaneous high-probability estimates without conditioning
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def good (b : ℝ) (P : z.Paths → Prop) :=
  z.weightOf (fun w => ¬P w) ≤ z.Z * Real.exp (-(b*z.loadB))

def Typical (P : ∀ z : Trial D, z.Paths → Prop) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ z in experiments D, z.good b (P z)

variable {z : Trial D} {P Q : ∀ z : Trial D, z.Paths → Prop}

theorem Typical.imp (hp : Typical P) (hq : ∀ᶠ z in experiments D,
    ∀ w, P z w → Q z w) : Typical Q := by
  obtain ⟨b,hb,he⟩ := hp
  refine ⟨b,hb,?_⟩
  filter_upwards [he,hq] with z hz hh
  exact (Stat.event_le _ z.positive (fun w => mt (hh w))).trans hz

theorem Typical.mono (hp : Typical P) (hq : ∀ z w, P z w → Q z w) : Typical Q :=
  hp.imp (Eventually.of_forall hq)

theorem good.weaken {p : z.Paths → Prop} {a b : ℝ} (hp : z.good a p) (hab : b ≤ a) :
    z.good b p :=
  le_trans hp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hab z.Jpos.le))) z.Zpos.le)

theorem Typical.and (hp : Typical P) (hq : Typical Q) :
    Typical (fun z w => P z w ∧ Q z w) := by
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,hb,hq⟩ := hq
  let c := min a b
  have hc := half_pos (lt_min ha hb)
  refine ⟨c/2,hc,?_⟩
  filter_upwards [hp,hq,room hc 2 0 (D:=D)] with z hp hq hr
  rw [pow_zero,mul_one] at hr
  have he := add_le_add (hp.weaken (min_le_left a b)) (hq.weaken (min_le_right a b))
  rw [good]
  apply le_trans (Stat.event_le _ z.positive (q:=fun w => ¬P z w ∨ ¬Q z w) (by tauto))
  apply ((Stat.event_or _ z.positive _ _).trans he).trans
  have hm := mul_le_mul_of_nonneg_right hr
    (mul_nonneg z.Zpos.le (Real.exp_pos (-(c*z.loadB))).le)
  rw [mul_left_comm (Real.exp _) z.Z,← Real.exp_add,
    show min a b/2*z.loadB + -(c*z.loadB) = -(c/2*z.loadB) by unfold c;ring] at hm
  rw [← two_mul]
  exact hm

theorem Typical.allSites {P : ∀ z : Trial D, Site z.L → z.Paths → Prop} {b : ℝ}
    (hb : 0 < b) (he : ∀ᶠ z in experiments D, ∀ x, z.good b (P z x)) :
    Typical (fun z w => ∀ x, P z x w) := by
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [he,room (half_pos hb) 1 3 (D:=D)] with z he hr
  apply le_trans (Stat.event_cover _ z.positive univ (fun x w => ¬P z x w) _
    (fun w h => by simpa using not_forall.mp h))
  apply (sum_le_sum (s:=univ) fun x _ => show z.weightOf (fun w => ¬P z x w) ≤ _ from he x).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  rw [one_mul,← vol] at hr
  apply (mul_le_mul_of_nonneg_right hr (mul_nonneg z.Zpos.le (Real.exp_pos _).le)).trans_eq
  rw [mul_left_comm,← Real.exp_add]; congr 2;ring

theorem good_exp {p : z.Paths → Prop} {f : z.Paths → ℝ} {a b : ℝ}
    (hm : z.expectation (fun w => Real.exp (f w)) ≤ z.countFactor*z.Z*Real.exp (a*z.loadB))
    (he : ∀ w, ¬p w → (a+2*b)*z.loadB ≤ f w)
    (hr : z.countFactor ≤ Real.exp (b*z.loadB)) : z.good b p := by
  have h := (Stat.event_exp _ z.positive _ f _ he).trans hm
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((a+2*b)*z.loadB))
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr z.Zpos.le)
    (Real.exp_pos _).le).trans_eq
  rw [mul_comm _ z.Z,mul_assoc,← Real.exp_add,mul_left_comm (Real.exp _) z.Z,← Real.exp_add]
  congr 2
  ring

end Trial

end Dilute
