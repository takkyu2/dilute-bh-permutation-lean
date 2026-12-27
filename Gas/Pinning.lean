module

public import Gas.Endpoints

/-!
# The flat tag block gives uniform spatial averages
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def meanSq (f : Config L k → ℝ) := (∑ U, f U^2) / volume L^k

theorem meanSq_nn (f : Config L k → ℝ) : 0 ≤ meanSq f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (volume_pos _).le _)

theorem meanSq_le {C : ℝ} {f : Config L k → ℝ} (hf : ∀ U, f U^2 ≤ C) : meanSq f ≤ C := by
  rw [meanSq,div_le_iff₀ (pow_pos (volume_pos _) _)]
  refine (sum_le_sum fun U _ => hf U).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,card_config,mul_comm]

variable (e : Slots N k) (g β : ℝ)

theorem flat_sandwich (f : Config L k → ℝ) :
    tagFlat L e * (mark e f * (mark e f * tagFlat L e)) = meanSq f • tagFlat L e := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext X
  simp only [← mulVec_mulVec,tagFlat_action,mark_apply,tags_asm,rest_asm,smul_mulVec,
    Pi.smul_apply,smul_eq_mul,← mul_assoc,← sum_mul,meanSq,sq]
  ring

theorem flat_sq (f : Config L k → ℝ) :
    sqT e g β (mark e f * tagFlat L e) = meanSq f * sqT e g β (tagFlat L e) := by
  simp only [sqT,ipT,transpose_mul,mark_tr,tagFlat_tr,tagFlat_mul,Matrix.mul_assoc,
    flat_sandwich,aveT_scale]

theorem sqT_project {P : Raw L N} (hp : Pᵀ = P) (hp' : P*P=P) (M : Raw L N) :
    sqT e g β (P*M) = ipT e g β M (P*M) := by
  rw [sqT,ipT,ipT,transpose_mul,hp,Matrix.mul_assoc,← Matrix.mul_assoc P,hp']

theorem sqT_change {A B : Raw L N} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : sqT e g β A ≤ r^2) (hb : sqT e g β B ≤ r^2) (hd : sqT e g β (A-B) ≤ s^2) :
    |sqT e g β A - sqT e g β B| ≤ 2*r*s := by
  have h₁ := abs_le.mp (ipT_small e hr hs ha hd)
  have h₂ := abs_le.mp (ipT_small e hr hs hb hd)
  rw [ipT_sub] at h₁ h₂
  rw [ipT_sym e g β B A] at h₂
  rw [abs_le,sqT,sqT]
  constructor <;> linarith

variable {e g β} {C R δ : ℝ} {f : Config L k → ℝ}

namespace Accuracy

variable (a : Accuracy e g β C R δ f)
include a

theorem flat : sqT e g β (tagFlat L e) ≤ R := by
  have h := ipT_project e g β (tagFlat_tr e L) (tagFlat_mul e L) 1
  rw [Matrix.mul_one] at h
  exact h.trans a.unit

theorem full : sqT e g β (sym L N) ≤ R := (ipT_full e g β L).le.trans a.r1

theorem swap_left :
    |sqT e g β (tagFlat L e * mark e f) - sqT e g β (sym L N * mark e f)| ≤ R*δ := by
  rw [abs_sub_comm,sqT_project e g β (sym_tr _ _) (sym_mul _ _),
    sqT_project e g β (tagFlat_tr e L) (tagFlat_mul e L),← ipT_sub,← Matrix.sub_mul]
  apply ipT_small e a.rt a.pos _ a.marked
  have h := mark_square e g β a.bound (1 : Raw L N)
  rw [Matrix.mul_one] at h
  rw [sq]
  exact h.trans (mul_le_mul a.cr a.unit (ipT_nn _ _ _ _) a.rt)

theorem swap_right :
    |sqT e g β (mark e f * sym L N) - meanSq f| ≤ 4*R^2*δ := by
  have hr : R ≤ R^2 := by nlinarith [a.r1]
  have hq := sqT_change e g β a.rt a.pos (a.full.trans hr) (a.flat.trans hr) a.plain
  have hh := sqT_change e g β a.rt (mul_nonneg a.rt a.pos)
    ((mark_square e g β a.bound (sym L N)).trans
      (by rw [sq];exact mul_le_mul a.cr a.full (ipT_nn _ _ _ _) a.rt))
    ((mark_square e g β a.bound (tagFlat L e)).trans
      (by rw [sq];exact mul_le_mul a.cr a.flat (ipT_nn _ _ _ _) a.rt))
    (by
      rw [← Matrix.mul_sub,mul_pow]
      exact (mark_square e g β a.bound _).trans
        (mul_le_mul (a.cr.trans hr) a.plain (ipT_nn _ _ _ _) (sq_nonneg _)))
  rw [flat_sq] at hh
  have h1 : sqT e g β (sym L N) = 1 := ipT_full e g β L
  rw [h1] at hq
  have h2 := mul_le_mul (meanSq_le a.bound |>.trans a.cr) hq (abs_nonneg _) a.rt
  rw [← abs_of_nonneg (meanSq_nn f),← abs_mul,abs_le] at h2
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,h2]

end Accuracy

end Dilute
