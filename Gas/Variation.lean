module

public import Gas.Heat

/-!
# Total variation of a one-step translate of the heat kernel
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {t : ℝ}

theorem line_abs (ht : 0 < t) :
    HasSum (fun n : ℤ => |skellam t n.natAbs - skellam t (n-1).natAbs|) (2*skellam t 0) := by
  let f (n : ℤ) := skellam t n.natAbs
  let h (n : ℤ) := if n ≤ 0 then f n else -f n
  have hs : Summable h := by
    refine (skellam_total ht.le).summable.of_norm_bounded ?_
    intro n
    simp only [h,Real.norm_eq_abs]
    split <;> simp [f,abs_of_nonneg (skellam_nn ht.le _)]
  have hn : HasSum (fun n : ℤ => if n = 1 then 2*skellam t 0 else 0)
      (2*skellam t 0) := by simpa using hasSum_ite_eq (1:ℤ) (2*skellam t 0)
  have hu := (hs.hasSum.sub ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr hs.hasSum)).add hn
  rw [sub_self,zero_add] at hu
  refine hu.congr_fun ?_
  intro n
  simp only [h,f,Function.comp_apply,Equiv.subRight_apply]
  by_cases h1 : n ≤ 0
  · have hh : skellam t (n-1).natAbs ≤ skellam t n.natAbs := skellam_decr ht (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    simp [h1,show n-1 ≤ 0 by omega,show n ≠ 1 by omega]
  have hh : skellam t n.natAbs ≤ skellam t (n-1).natAbs := skellam_decr ht (by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  by_cases hx : n = 1
  · subst n
    norm_num;ring
  simp only [ite_eq_right h1,ite_eq_right hx,ite_eq_right (show ¬n-1 ≤ 0 by omega)]
  ring

theorem periodic_abs (L : ℕ) (ht : 0 < t) :
    ∑ z, |periodic L t z - periodic L t (z-1)| ≤ 2*skellam t 0 := by
  let d := fun z => periodic L t z - periodic L t (z-1)
  let s := fun z => if 0 ≤ d z then (1:ℝ) else -1
  let u (z : Coord L) (n : ℤ) :=
    if (n : Coord L) = z then s z * (skellam t n.natAbs - skellam t (n-1).natAbs) else 0
  have he (z : Coord L) : HasSum (u z) |d z| := by
    have hs := (periodic_hasSum ht.le z).sub
      ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr (periodic_hasSum ht.le (z-1)))
    have hh : |d z| = s z * d z := by
      unfold s;split
      next hp => rw [one_mul,abs_of_nonneg hp]
      next hp => rw [neg_mul,one_mul,abs_of_neg (lt_of_not_ge hp)]
    rw [hh]
    apply (hs.mul_left (s z)).congr_fun
    intro n
    simp [u]
    split_ifs <;> simp
  refine hasSum_le (f := fun n => ∑ z, u z n) ?_ (hasSum_sum fun z _ => he z) (line_abs ht)
  intro n
  simp only [u,sum_ite_eq,mem_univ,ite_true,s]
  split
  · rw [one_mul];exact le_abs_self _
  rw [neg_mul,one_mul];exact neg_le_abs _

theorem axis_abs (ht : 0 < t) (x : Site L) (a : Fin 3) :
    (∑ y, |walk L t x y - walk L t (x+step L a) y|) ≤ 2*skellam t 0 := by
  let f (j : Fin 3) (z : Coord L) :=
    if j = a then |periodic L t z - periodic L t (z-1)| else periodic L t z
  have he (y : Site L) :
      |walk L t x y - walk L t (x+step L a) y| = ∏ j, f j ((y-x) j) := by
    let w := y-x
    have h (j : Fin 3) (hj : j ∈ univ.erase a) :
        periodic L t ((y-(x+step L a)) j) = periodic L t (w j) := by
      simp [w,step,(mem_erase.mp hj).1]
    have h' (j : Fin 3) (hj : j ∈ univ.erase a) :
        f j (w j) = periodic L t (w j) := ite_eq_right (mem_erase.mp hj).1
    rw [walk_product ht.le,walk_product ht.le]
    rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _
      (fun j => periodic L t ((y-(x+step L a)) j)) (mem_univ a),
      ← mul_prod_erase _ (fun j => f j ((y-x) j)) (mem_univ a),prod_congr rfl h]
    change |periodic L t (w a) * (∏ j ∈ univ.erase a, periodic L t (w j)) - _| =
      f a (w a) * (∏ j ∈ univ.erase a, f j (w j))
    rw [prod_congr rfl h',← sub_mul,abs_mul,abs_of_nonneg (prod_nonneg
        fun j _ => (periodic_pos ht (w j)).le)]
    simp [step,f,w,sub_add_eq_sub_sub]
  simp_rw [he]
  have hm := Equiv.sum_comp (Equiv.subRight x) (fun w => ∏ j, f j (w j))
  simp only [Equiv.subRight_apply] at hm
  rw [hm,← Fintype.prod_sum (κ := fun _ : Fin 3 => Coord L) f,
    ← mul_prod_erase _ _ (mem_univ a)]
  have hu (j) (hj : j ∈ univ.erase a) : ∑ z, f j z = 1 := by
    simp only [f,ite_eq_right (mem_erase.mp hj).1,periodic_sum _ ht.le]
  rw [prod_eq_one hu,mul_one]
  simpa [f] using periodic_abs L ht

theorem walk_gradient (ht : 0 ≤ t) (x : Site L) (a : Fin 3) :
    (∑ y, |walk L t x y - walk L t (x+step L a) y|) ≤ 4 / Real.sqrt (1+t) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    have e (y : Site L) : |walk L 0 x y - walk L 0 (x+step L a) y| ≤
        walk L 0 x y + walk L 0 (x+step L a) y := by
      simpa only [abs_of_nonneg (walk_nonneg (le_refl _) _ _)] using
        abs_sub (walk L 0 x y) (walk L 0 (x+step L a) y)
    refine (sum_le_sum (fun y _ => e y)).trans ?_
    rw [sum_add_distrib,walk_row,walk_row]
    norm_num
  refine (axis_abs h x a).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [central_all h 0]

end Dilute
