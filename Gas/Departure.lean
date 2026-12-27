module

public import Gas.TipUpper

/-!
# Large displacements among paths starting in a specified ball
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def reject (A : ℝ) (c : z.Point) (P : z.Path → Prop) (w : z.Paths) :=
  (census (A*z.h) c (z.S.start w)).filter (fun i => P (w i))

theorem reject_sum (A : ℝ) (c : z.Point) (P : z.Path → Prop) (w : z.Paths) :
    ((z.reject A c P w).card:ℝ) = ∑ i, flag (z.S.src (w i) ∈ z.zone A c)*flag (P (w i)) := by
  rw [reject,census,filter_filter,← sum_flag]
  apply sum_congr rfl
  intro i _
  simp only [in_zone,Segment.start,Function.comp_apply,flag,ite_mul,one_mul,zero_mul,← ite_and]
  by_cases h : separation c (z.S.src (w i)) ≤ A*z.h ∧ P (w i) <;> simp [h]

def departures (A R : ℝ) (w : z.Paths) (c : z.Point) :=
  z.reject A c (fun u => R*z.h < separation (z.S.src u) (z.S.dst u)) w

theorem stay_near {A ε : ℝ} (hd : 0 < D) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ R ≥ (1:ℝ), Typical (D:=D) (fun z w => ∀ c,
      ((z.departures A R w c).card:ℝ) ≤ ε*z.loadB) := by
  obtain ⟨m,hm,b,hb,he⟩ := small_test hd hε
  let K := 27*A^3*Real.exp (A/4)*walkCost
  let R := 1+2*K/m
  have hk : 0 < K := by have := walkCost_pos;have := zero_lt_one.trans_le hA;unfold K;positivity
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R,hr,Typical.allSites hb ?_⟩
  filter_upwards [he,fine_mesh D] with z hz ha
  intro c
  simp only [departures,reject_sum]
  let f (x y : z.Point) := flag (R*z.h < separation x y)
  refine hz c (fun w => flag (z.S.src w ∈ z.zone A c)*f (z.S.src w) (z.S.dst w))
    (fun _ => mul_nonneg (flag_nn _) (flag_nn _))
    (fun _ => (mul_le_of_le_one_left (flag_nn _) (flag_le _)).trans (flag_le _)) ?_
  have hf (x y : z.Point) : f x y ≤ m/K * Real.exp (separation x y/(2*z.h)) := by
    unfold f flag
    split
    next h =>
      have ht := z.a.hp
      have hv := (lt_div_iff₀ (show 0 < 2*z.h by positivity)).mpr (by
        linarith only [h] : R/2*(2*z.h) < separation x y)
      rw [div_mul_eq_mul_div,le_div_iff₀ hk,one_mul]
      have h1 : K/m ≤ Real.exp (separation x y/(2*z.h)) := by
        linarith only [hv,Real.add_one_le_exp (separation x y/(2*z.h)),
          show R=1+2*(K/m) by unfold R;ring]
      rw [mul_comm];exact (div_le_iff₀ hm).mp h1
    positivity
  have hx := ha.free_tip c false (z.zone A c)
    (fun x hx => (z.in_zone A c x).mp hx) (div_pos hm hk).le hf
  apply hx.trans
  have := walkCost_pos
  apply (mul_le_mul_of_nonneg_right (z.zone_size hA c) (by positivity :
    0 ≤ m/K*Real.exp (A/4)*walkCost)).trans_eq
  field_simp
  unfold K
  ring

end Trial

end Dilute
