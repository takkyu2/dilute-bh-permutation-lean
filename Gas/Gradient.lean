module

public import Gas.Variation
public import Gas.Potential

/-!
# Summable spatial gradients for the scattering correction
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {r : ℝ}

theorem potWalk_grad (hr : 0 ≤ r) (x : Site L) (a : Fin 3) :
    ∑ y, |potWalk (r^2) x y - potWalk (r^2) (x+step L a) y| ≤ 8*r := by
  let d (t : ℝ) (y : Site L) := potWalk t x y - potWalk t (x+step L a) y
  let e (t : ℝ) (y : Site L) := walk L t x y - walk L t (x+step L a) y
  let z (y : Site L) : ℝ := if 0 ≤ d (r^2) y then 1 else -1
  let h (t : ℝ) := (∑ y, z y * d t y) - 8 * Real.sqrt (1+t)
  let b (t : ℝ) := (∑ y, z y * e t y) - 4 / Real.sqrt (1+t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt h (b t) t := by
    have he (y) : HasDerivAt (fun u => z y * d u y) (z y * e t y) t :=
      ((potWalk_deriv t x y).sub (potWalk_deriv t (x+step L a) y)).const_mul _
    have hs := (((hasDerivAt_id' t).const_add 1).sqrt (by positivity)).const_mul (8:ℝ)
    have hp : 8 * (1 / (2 * Real.sqrt (1+t))) = 4 / Real.sqrt (1+t) := by ring
    rw [hp] at hs
    exact (HasDerivAt.fun_sum fun y _ => he y).sub hs
  have he (t : ℝ) (ht : 0 ≤ t) : b t ≤ 0 := by
    refine sub_nonpos.mpr ((sum_le_sum (fun y _ => ?_)).trans (walk_gradient ht x a))
    change z y * e t y ≤ |e t y|
    unfold z;split
    · simpa only [one_mul] using le_abs_self (e t y)
    rw [neg_mul,one_mul];exact neg_le_abs _
  have hh : AntitoneOn h (Set.Icc 0 (r^2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt)
      (fun t ht => he t (interior_subset ht).1)
  have hv := hh (Set.left_mem_Icc.mpr (sq_nonneg r)) (Set.right_mem_Icc.mpr (sq_nonneg r))
    (sq_nonneg r)
  have ha (y) : z y * d (r^2) y = |d (r^2) y| := by
    unfold z;split
    next hp => rw [abs_of_nonneg hp,one_mul]
    next hp => rw [abs_of_neg (lt_of_not_ge hp),neg_mul,one_mul]
  simp only [h,ha,show d 0 = (fun _ => 0) by funext y;simp [d],mul_zero,sum_const_zero,
    add_zero,Real.sqrt_one] at hv
  have hu : Real.sqrt (1+r^2) ≤ 1+r := (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  change ∑ y, |d (r^2) y| ≤ _
  linarith only [hu,hv]

end Dilute
