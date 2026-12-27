module

public import Gas.Spatial

/-!
# Exponential displacement bounds for the periodic walk
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {a t : ℝ}

theorem diffuse_high (ht : 0 ≤ t) {b : ℝ} {f : Landscape L}
    (hf : ∀ x, -(lap L *ᵥ f) x ≤ b*f x) (x : Site L) :
    diffuse t f x ≤ Real.exp (b*t) * f x := by
  have h := diffuse_comparison ht (-b) (fun _ => -f) (fun _ _ => 0)
    (fun _ _ => hasDerivAt_const _ _) (by
      intro _ _ y
      simpa only [mulVec_neg,Pi.neg_apply,neg_mul,mul_neg,neg_neg,add_zero] using hf y) x
  rw [diffuse,mulVec_neg,Pi.neg_apply,Pi.neg_apply,neg_mul,Real.exp_neg,
    mul_neg,neg_le_neg_iff,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),mul_comm] at h
  exact h

theorem cosh_small (ha : |a| ≤ 1) : Real.cosh a ≤ 1+a^2 := by
  have hv : a^2/2 ≤ 1 := by
    linarith only [sq_abs a,pow_le_pow_left₀ (abs_nonneg _) ha 2]
  have hz := Real.abs_exp_sub_one_le (show |a^2/2| ≤ 1 by rwa [abs_of_nonneg (by positivity)])
  rw [abs_of_nonneg (by positivity : 0 ≤ a^2/2)] at hz
  linarith only [le_abs_self (Real.exp (a^2/2)-1),hz,Real.cosh_le_exp_half_sq a]

def axisTilt (a : ℝ) (z : CircleIndex L) := Real.cosh (a*(radius z:ℝ))

theorem radius_abs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rcases z.natAbs_eq with he|he
  · conv_rhs => rw [he,Int.cast_natCast,abs_of_nonneg (by positivity)]
  conv_rhs => rw [he,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity)]

theorem axisTilt_int (L : ℕ) (a : ℝ) (z : ℤ) :
    axisTilt a (z : CircleIndex L) ≤ Real.cosh (a*z) := by
  rw [axisTilt,Real.cosh_le_cosh,abs_mul,abs_mul,show |(radius (z : CircleIndex L):ℝ)| = (radius (z : CircleIndex L):ℝ) from abs_of_nonneg (Nat.cast_nonneg _),← radius_abs]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (radius_int L z)) (abs_nonneg _)

theorem axisTilt_bound (a : ℝ) (z : CircleIndex L) :
    axisTilt a (z+1) + axisTilt a (z-1) ≤ 2*Real.cosh a * axisTilt a z := by
  have h := add_le_add (axisTilt_int L a (z.valMinAbs+1)) (axisTilt_int L a (z.valMinAbs-1))
  rw [Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_one,z.coe_valMinAbs,
    Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_one,mul_add,mul_sub,mul_one,Real.cosh_add,
    Real.cosh_sub] at h
  have he : axisTilt a z = Real.cosh (a*z.valMinAbs) := by
    rw [axisTilt,radius,radius_abs,← Real.cosh_abs (a*|_|),abs_mul,abs_abs,
      ← abs_mul,Real.cosh_abs]
  rw [he]; linarith only [h]

theorem axis_tilt_mgf (ht : 0 ≤ t) (ha : |a| ≤ 1) (x : Site L) (i : Axis) :
    ∑ y, walk L t x y * axisTilt a (y i-x i) ≤ Real.exp (6*a^2*t) := by
  let f := fun y : Site L => axisTilt a (y i-x i)
  have h (y : Site L) (j : Axis) : f (y+step L j) + f (y-step L j) ≤
      2*(1+a^2)*f y := by
    have hn : 0 ≤ f y := (Real.cosh_pos _).le
    by_cases h : i = j
    · subst j
      simp only [f,Pi.add_apply,Pi.sub_apply,step,Pi.single_eq_same]
      rw [add_sub_right_comm,sub_right_comm]
      exact (axisTilt_bound _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cosh_small ha) zero_le_two) hn)
    have h1 : f (y+step L j) = f y := by simp [f,step,h]
    have h2 : f (y-step L j) = f y := by simp [f,step,h]
    rw [h1,h2]
    linarith only [mul_nonneg (sq_nonneg a) hn]
  have he (y) : -(lap L *ᵥ f) y ≤ 6*a^2*f y := by
    have hh := sum_le_sum (s:=univ) fun j _ => h y j
    simp only [sum_const,nsmul_eq_mul,Axis,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
    rw [lap_vec]
    linarith only [hh]
  have hh := diffuse_high ht he x
  rw [show f x = 1 by simp [f,axisTilt,radius],mul_one] at hh
  exact hh

theorem heat_tilt (ht : 0 ≤ t) (ha : |a| ≤ 1) (x : Site L) :
    ∑ y, walk L t x y * Real.exp (a*separation x y) ≤ 6*Real.exp (6*a^2*t) := by
  have h (y : Site L) : Real.exp (a*separation x y) ≤ ∑ i, 2 * axisTilt a (y i-x i) := by
    rw [sep_symm,separation,shell]
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (univ : Finset Axis) univ_nonempty
      (fun j => radius ((y-x) j))
    rw [he]
    apply le_trans _ (single_le_sum (f:=fun j => 2 * axisTilt a (y j-x j))
      (fun j _ => mul_nonneg zero_le_two (Real.cosh_pos _).le) hi)
    rw [Pi.sub_apply,axisTilt,Real.cosh_eq]
    linarith only [Real.exp_pos (-(a*(radius (y i-x i):ℝ)))]
  apply (sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_left (h y)
    (walk_nonneg ht x y)).trans
  simp only [mul_sum,mul_left_comm _ (2:ℝ)]
  rw [sum_comm]
  simp only [← mul_sum]
  have hh := sum_le_sum (s:=univ) fun i _ => axis_tilt_mgf ht ha x i
  simp only [sum_const,nsmul_eq_mul,Axis,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
  linarith only [hh]

end Dilute
