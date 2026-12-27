module

public import Gas.Ray

/-!
# A positive floor after integrating a bridge against its fixed exterior
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A H M : ℝ}

def motionNeeded (D A : ℝ) := wingPeak D*24*walkCost/floorLocal D A

def rayOffset (D A M : ℝ) := 4*wingPeak D*M/floorLocal D A

def rayFloor (D A M : ℝ) := Real.exp (-(rayOffset D A M))*(floorLocal D A/2)

theorem rayFloor_pos (D A M : ℝ) : 0 < rayFloor D A M :=
  mul_pos (Real.exp_pos _) (half_pos (floorLocal_pos D A))

theorem tangent_flag (p : Prop) (s t : ℝ) (hs : 0 ≤ s) :
    Real.exp (-t) * ((t+1)*(1-flag (¬p))-s) ≤ flag p * Real.exp (-s) := by
  by_cases hp : p
  · simp only [flag,hp,not_true,ite_false,ite_true,sub_zero,mul_one,one_mul]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-s)) (Real.exp_pos (-t)).le
    rw [← Real.exp_add,show -t + (t-s) = -s by ring] at he
    convert he using 2
    ring
  simp only [flag,hp,not_false_eq_true,ite_true,ite_false,sub_self,mul_zero,zero_sub,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hs)

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem good_free {x y : z.Point} (ha : 1 ≤ A) (hx : separation x y ≤ A*z.h)
    (hm : motionNeeded D A ≤ H) :
    floorLocal D A / 2 ≤ z.h^3 * (onePath z.S x y (fun _ => 1) -
      onePath z.S x y (fun w => flag (H*z.h < z.motion w))) := by
  have hd := z.a.d0
  have hh := z.a.hp
  have hc := floorLocal_pos D A
  have hp := wingPeak_pos hd
  have hw := walkCost_pos
  unfold motionNeeded at hm
  have hH := lt_of_lt_of_le (by positivity) hm
  have he := walk_local (D:=D) (z.a.d1.trans z.a.h1)
    (t:=2*tickSpan z.h D) (by linarith only [z.a.span_min])
    (by linarith only [z.a.span_cap,z.a.span_min]) (by
      unfold tickSpan
      field_simp
      nlinarith only [sq_nonneg z.h]) ha hx
  have hb := a.rough_markov hH x y
  have hb' : wingPeak D*12*walkCost/H ≤ floorLocal D A/2 := by
    rw [div_le_iff₀ hH]
    rw [div_le_iff₀ hc] at hm
    linarith only [hm]
  rw [onePath_apply,a.wing_free]
  rw [div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity)] at hb
  linarith only [he,hb,hb']

theorem cost_free (w : z.Paths) (F : Finset (Fin z.N)) (x y : z.Point)
    (hx : z.externalPrice false x w F ≤ M) (hy : z.externalPrice true y w F ≤ M) :
    z.h^3 * onePath z.S x y (fun u => ∑ i ∈ F, z.S.cost u (w i)) ≤ 2*wingPeak D*M := by
  have hh := z.a.hp
  rw [Stat.sum_apply _ F (fun i u => z.S.cost u (w i))]
  have he := sum_le_sum (s:=F) (fun i _ => a.one_contact x y (w i))
  simp only [← mul_sum,sum_add_distrib] at he
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hh.le _)).trans
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 3 hh.ne')]
  exact (mul_le_mul_of_nonneg_left (add_le_add hx hy) (wingPeak_pos z.a.d0).le).trans_eq (by ring)

theorem ray_lower {x y : z.Point} (ha : 1 ≤ A) (hx : separation x y ≤ A*z.h)
    (hm : motionNeeded D A ≤ H) (hp : 0 ≤ M) (w : z.Paths) (F)
    (h1 : z.externalPrice false x w F ≤ M) (h2 : z.externalPrice true y w F ≤ M) :
    rayFloor D A M ≤ ∑ u, z.ray x y H w F u := by
  let t := rayOffset D A M
  have hh := z.a.hp
  have ht : 0 ≤ t := by
    have := wingPeak_pos z.a.d0
    have := floorLocal_pos D A
    unfold t rayOffset;positivity
  let E := onePath z.S x y
  let c (u) := ∑ i ∈ F, z.S.cost u (w i)
  let p (u) := z.motion u ≤ H*z.h
  have he := onePath_mono z.S x y (a:=fun u => Real.exp (-t) *
    ((t+1)*(1-flag (¬p u))-c u)) (b:=fun u => flag (p u)*Real.exp (-c u))
      (fun u => tangent_flag (p u) (c u) t (sum_nonneg fun _ _ => z.S.repels _ _))
  rw [Stat.scale] at he
  change Real.exp (-t) * E ((fun u => (t+1)*(1-flag (¬p u))) - c) ≤ _ at he
  rw [map_sub,Stat.scale] at he
  change Real.exp (-t) * ((t+1)*E ((fun _ => 1) - (fun u => flag (¬p u))) - E c) ≤ _ at he
  simp only [map_sub,p,not_le] at he
  have ht' : t*(floorLocal D A/2) = 2*wingPeak D*M := by
    have := floorLocal_pos D A
    unfold t rayOffset;field_simp;ring
  apply le_trans _ ((mul_le_mul_of_nonneg_left he (pow_nonneg hh.le 3)).trans_eq ?_)
  · rw [mul_left_comm,rayFloor]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hu := mul_le_mul_of_nonneg_left (a.good_free ha hx hm) (show 0 ≤ t+1 by positivity)
    unfold E c
    linarith only [hu,a.cost_free w F x y h1 h2,ht']
  change z.h^3 * (∑ u, flag (z.motion u ≤ H*z.h)*Real.exp (-c u)*
    z.S.trialPath (fun _ => 1) x y u) = _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by unfold ray c;ring
end Fine

end Trial

end Dilute
