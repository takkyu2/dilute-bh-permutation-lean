module

public import Gas.Face

/-!
# Detecting a macroscopic local population in an actual ball
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def census (R : ℝ) (c : Site L) (X : Config L N) := univ.filter (fun i => separation c (X i) ≤ R)

def coreRadius (D : ℝ) := 4*D^60 * (80000*D^452*D^205)
def coreRate (D : ℝ) := 1/(4*D^452)
def wideHalo (h D : ℝ) (c : Site L) := halo (4*(D^60*h)) c

namespace Bulk
variable {g β h D : ℝ} (a : Bulk L N g β h D)
include a

theorem wideHalo_tail (c : Site L) : canonicalProb (N:=N) g β⁻¹
    (fun m => D^205*cellMass L N h ≤ countW (wideHalo h D c) m) ≤
      Real.exp (-(cellMass L N h/D^466)) := by
  have hd := a.d0
  have hh := a.hp
  have hv := a.ρ
  have hR : 1 ≤ 4*(D^60*h) := by linarith only [a.width.1]
  have hu : 2 ≤ (4*(D^60*h))^2*(g*rho L N) := by
    have h1 : 2*h ≤ 4*(D^60*h) := by
      linarith only [le_mul_of_one_le_left hh.le (one_le_pow₀ a.d1 (n:=60)),hh]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) a.u0.le,
      a.identity]
  apply le_trans (a.soft_upper le_rfl (by omega) (halo_soft hR hu c) ?_)
  · rw [Real.exp_le_exp,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
    have he := a.grow (by decide : 2 ≤ 205+466)
    rw [pow_add] at he
    linarith only [mul_le_mul_of_nonneg_left he a.bpos.le]
  apply (mul_le_mul_of_nonneg_left (halo_sum hR c) (by positivity)).trans
  have hb : (8:ℝ)*30000*4^3 ≤ D^8 := by
    linarith only [a.grow (by decide : 2 ≤ 8),pow_le_pow_left₀ (by norm_num) a.big 2]
  unfold cellMass
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ D^197*rho L N*h^3 by positivity)]

theorem probe_far {c x : Site L} (hx : coreRadius D * h ≤ separation c x) :
    probe h D c x ≤ 1/(4*D^452*D^205) * wideHalo h D c x := by
  let R := D^60*h
  have hp : 0 < R := zero_lt_one.trans_le a.width.1
  have hd := a.d0
  have hb : 2*(1/(2*R)) = 1/R := by field_simp
  have he := heat_decay (sq_nonneg R) hp (by linarith) a.width.2
    (a:=1/(2*R)) (by positivity) (by rw [hb];exact div_le_self zero_le_one a.width.1)
    (by rw [hb,one_div,inv_mul_cancel₀ hp.ne']) le_rfl c x
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ R^3/5 by positivity)).trans
  rw [← mul_assoc,show R^3/5*(100000/R^3) = 20000 by field_simp;norm_num]
  change _ ≤ _ * Real.exp (-(separation c x/(4*R)))
  have hr : 80000*D^452*D^205 ≤ separation c x/(4*R) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by unfold R coreRadius;ring)) hx
  have hh := (hr.trans (by linarith only [Real.add_one_le_exp (separation c x/(4*R))] :
    separation c x/(4*R) ≤ Real.exp (separation c x/(4*R))))
  have hw : -(1/(2*R)*separation c x) =
      -(separation c x/(4*R)) + -(separation c x/(4*R)) := by ring
  rw [hw,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [hh]

theorem probe_count {c : Site L} (X : Config L N)
    (hl : (cellMass L N h/D^452)/2 < countW (probe h D c) (pack X))
    (hu : countW (wideHalo h D c) (pack X) < D^205*cellMass L N h) :
    coreRate D * cellMass L N h ≤ ((census (coreRadius D*h) c X).card:ℝ) := by
  have hd := a.d0
  have he (i) : probe h D c (X i) ≤
      (if separation c (X i) ≤ coreRadius D*h then 1 else 0) +
       1/(4*D^452*D^205) * wideHalo h D c (X i) := by
    split
    · exact le_add_of_le_of_nonneg ((a.probe_softly c).le _)
        (mul_nonneg (by positivity) (halo_pos _ _ _).le)
    next h => rw [zero_add]; exact a.probe_far (le_of_not_ge h)
  have hg := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
    ← count_labels,← count_labels] at hg
  have hf := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 1/(4*D^452*D^205) by positivity)
  rw [show 1/(4*D^452*D^205)*(D^205*cellMass L N h) = coreRate D * cellMass L N h from
    by unfold coreRate;field_simp] at hf
  unfold census coreRate
  unfold coreRate at hf
  rw [show cellMass L N h / D^452/2 = 2*(1/(4*D^452)*cellMass L N h) by field_simp;ring] at hl
  linarith only [hl,hg,hf]

end Bulk

end Dilute
