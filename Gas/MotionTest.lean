module

public import Gas.Departure
public import Gas.WingRead

/-!
# A single additive criterion for the whole path near both ends
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A R H : ℝ}

def rough (A R H : ℝ) (c : z.Point) (w : z.Paths) :=
  z.reject A c (fun u => z.S.dst u ∈ z.zone R c ∧ H*z.h < z.motion u) w

def roughFlag (A R H : ℝ) (c : z.Point) (u : z.Path) :=
  flag (z.S.src u ∈ z.zone A c)*flag (z.S.dst u ∈ z.zone R c ∧ H*z.h < z.motion u)

theorem free_zones (c : z.Point) {f : z.Path → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (ha : 1 ≤ A) (hr : 1 ≤ R)
    (hs : ∀ w, f w ≠ 0 → z.S.src w ∈ z.zone A c ∧ z.S.dst w ∈ z.zone R c)
    (hu : ∀ x y, onePath z.S x y f ≤ C) :
    z.freeCost c f ≤ 27*(R*z.h)^3 * (27*(A*z.h)^3 * (Real.exp (A/8)*Real.exp (R/8)*C)) := by
  have hp := z.a.hp
  have he (x y) :
      spread z.h c x * spread z.h c y * onePath z.S x y f ≤
      if y ∈ z.zone R c then (if x ∈ z.zone A c then Real.exp (A/8)*Real.exp (R/8)*C else 0)
      else 0 := by
    have hh (x : z.Point) (r : ℝ) (hx : x ∈ z.zone r c) :
        spread z.h c x ≤ Real.exp (r/8) := by
      rw [spread,Real.exp_le_exp]
      field_simp
      linarith only [(z.in_zone r _ _).mp hx]
    by_cases h : x ∈ z.zone A c ∧ y ∈ z.zone R c
    · rw [ite_eq_left h.2,ite_eq_left h.1]
      apply (mul_le_mul_of_nonneg_left (hu x y)
        (mul_nonneg (spread_pos _ _ _).le (spread_pos _ _ _).le)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hh _ _ h.1) (hh _ _ h.2)
        (spread_pos _ _ _).le (Real.exp_pos _).le) hc
    have hz : onePath z.S x y f = 0 := by
      rw [onePath_support z.S x y (q:=0) (f:=f) (by
        intro w hw hv
        by_contra hn
        apply h
        rw [← hw,← hv]
        exact hs w hn),map_zero]
    rw [hz,mul_zero]
    split_ifs <;> positivity
  apply le_trans (sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun x _ => he x y)
  simp only [← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul (z.zone_size hr _) (mul_le_mul_of_nonneg_right (z.zone_size ha _)
    (by positivity)) (by positivity) (by have := zero_lt_one.trans_le hr;positivity)

theorem Fine.rough_markov {z : Trial D} (a : z.Fine) (hH : 0 < H) (x y : z.Point) :
    onePath z.S x y (fun w => flag (H*z.h < z.motion w)) ≤
      (wingPeak D*12*walkCost/H)/z.h^3 := by
  have hh := z.a.hp
  apply le_of_mul_le_mul_left _ (mul_pos hH hh)
  rw [← Stat.scale]
  have he (w : z.Path) : H*z.h * flag (H*z.h < z.motion w) ≤ z.motion w := by
    rw [flag];split
    next h => rw [mul_one];exact h.le
    rw [mul_zero];exact z.motion_ge w
  exact (onePath_mono _ _ _ he).trans ((a.motion_bound x y).trans_eq (by field_simp))

theorem Fine.rough_fee {z : Trial D} (a : z.Fine) (hA : 1 ≤ A) (hR : 1 ≤ R) (hH : 0 < H)
    (c : z.Point) :
    z.freeCost c (z.roughFlag A R H c) ≤
      (27*R^3*27*A^3*(Real.exp (A/8)*Real.exp (R/8))*wingPeak D*12*walkCost)/H*z.h^3 := by
  have hd := z.a.d0
  have hh := z.a.hp
  have hw := walkCost_pos
  have hp := show 0 ≤ wingPeak D by unfold wingPeak;positivity
  apply le_trans (z.free_zones (A:=A) (R:=R) c (C:=(wingPeak D*12*walkCost/H)/z.h^3)
    (by positivity) hA hR ?_ ?_)
  · exact le_of_eq (by field_simp)
  · intro w
    simp only [roughFlag,flag,ite_mul,one_mul,zero_mul,← ite_and]
    split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true,not_true_eq_false,
      false_implies,true_implies]; tauto
  intro x y
  apply le_trans _ (a.rough_markov hH x y)
  apply onePath_mono
  intro w
  exact (mul_le_of_le_one_left (flag_nn _) (flag_le _)).trans (flag_mono And.right)

theorem motion_limit {ε : ℝ} (hd : 0 < D) (hA : 1 ≤ A) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ H > (0:ℝ), Typical (D:=D) (fun z w => ∀ c, ((z.rough A R H c w).card:ℝ) ≤ ε*z.loadB) := by
  obtain ⟨m,hm,b,hb,he⟩ := small_test hd hε
  let V := 27*R^3*27*A^3*(Real.exp (A/8)*Real.exp (R/8))*wingPeak D*12*walkCost
  have hv : 0 < V := by
    have := zero_lt_one.trans_le hA;have := zero_lt_one.trans_le hR;have := walkCost_pos
    unfold V wingPeak;positivity
  have hh := div_pos hv hm
  refine ⟨V/m,hh,Typical.allSites hb ?_⟩
  filter_upwards [he,fine_mesh D] with z hz hf
  intro c
  simp only [rough,reject_sum]
  apply hz c (z.roughFlag A R (V/m) c)
    (fun _ => mul_nonneg (flag_nn _) (flag_nn _))
    (fun _ => (mul_le_of_le_one_left (flag_nn _) (flag_le _)).trans (flag_le _))
  apply (hf.rough_fee hA hR hh c).trans_eq
  change V/(V/m)*z.h^3 = _
  field_simp

end Trial

end Dilute
