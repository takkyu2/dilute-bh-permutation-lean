module

public import Gas.RateTools

/-!
# Distance and a second moment for the walk on the periodic cube
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem radius_add (x y : CircleIndex L) : radius (x+y) ≤ radius x + radius y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

@[simp] theorem radius_neg (x : CircleIndex L) : radius (-x) = radius x :=
  ZMod.natAbs_valMinAbs_neg x

theorem radius_nat (L n : ℕ) : radius (n : CircleIndex L) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : radius (1 : CircleIndex L) ≤ 1 := by
      have ht := ZMod.valMinAbs_natCast_of_le_half (n:=L+3) (by omega : 1 ≤ (L+3)/2)
      simp only [Nat.cast_one] at ht
      simp [radius,ht]
    rw [Nat.cast_succ]
    exact (radius_add _ _).trans (Nat.add_le_add ih h1)

theorem radius_int (L : ℕ) (n : ℤ) : radius (n : CircleIndex L) ≤ n.natAbs := by
  rcases n.natAbs_eq with h|h
  · conv_lhs => rw [h,Int.cast_natCast]
    exact radius_nat _ _
  conv_lhs => rw [h,Int.cast_neg,Int.cast_natCast,radius_neg]
  exact radius_nat _ _

def separation (x y : Site L) : ℝ := shell (x-y)
def distanceSq (x y : Site L) : ℝ := ∑ j, (radius (x j - y j):ℝ)^2

theorem sep_nn (x y : Site L) : 0 ≤ separation x y := Nat.cast_nonneg _

theorem sep_triangle (x y z : Site L) : separation x z ≤ separation x y + separation y z := by
  unfold separation
  rw [← Nat.cast_add,Nat.cast_le]
  exact Finset.sup_le fun i _ => by
    rw [show x-z = (x-y)+(y-z) by abel]
    exact (radius_add _ _).trans (Nat.add_le_add (in_shell _ _) (in_shell _ _))

theorem sep_symm (x y : Site L) : separation x y = separation y x := by
  rw [separation,separation,← neg_sub y x]
  simp only [shell,Pi.neg_apply,radius_neg]

theorem sep_sq (x y : Site L) : separation x y ^ 2 ≤ distanceSq x y := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty
    (fun i => radius ((x-y) i))
  rw [separation,shell,hj]
  exact single_le_sum (f := fun a => (radius (x a - y a):ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem spatial_card (x : Site L) {r : ℝ} (hr : 1 ≤ r) :
    (#{y | separation x y ≤ r} : ℝ) ≤ 27*r^3 := by
  let f (y : Site L) (a : Fin 3) := ((x-y) a).valMinAbs
  have hi : Function.Injective f := fun y z he => by
    have hx : x-y = x-z := funext fun a => ZMod.injective_valMinAbs (congrFun he a)
    exact sub_right_injective hx
  have he : #{y | separation x y ≤ r} ≤ (cubeZ ⌊r⌋₊).card := by
    apply card_le_card_of_injOn f _ hi.injOn
    intro y hy
    rw [SetLike.mem_coe,cubeZ_mem]
    exact fun i => (in_shell _ i).trans (Nat.le_floor (mem_filter.mp hy).2)
  rw [cubeZ_card] at he
  apply le_trans (Nat.cast_le.mpr he)
  push_cast
  have hh : 2*(⌊r⌋₊:ℝ)+1 ≤ 3*r := by linarith only [hr,Nat.floor_le (by linarith : 0 ≤ r)]
  exact (pow_le_pow_left₀ (by positivity) hh 3).trans_eq (by ring)

theorem radius_sq_int (L : ℕ) (z : ℤ) : (radius (z : CircleIndex L):ℝ)^2 ≤ (z:ℝ)^2 := by
  have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by
    rcases z.natAbs_eq with h|h
    · conv_rhs => rw [h,Int.cast_natCast]
    conv_rhs => rw [h,Int.cast_neg,Int.cast_natCast,neg_sq]
  exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (radius_int L z)) 2).trans_eq he

theorem radius_diff (x : CircleIndex L) :
    (radius (x+1):ℝ)^2 + (radius (x-1):ℝ)^2 ≤ 2*(radius x:ℝ)^2 + 2 := by
  have h := radius_sq_int L (x.valMinAbs+1)
  have g := radius_sq_int L (x.valMinAbs-1)
  rw [Int.cast_add,Int.cast_one,x.coe_valMinAbs,Int.cast_add,Int.cast_one] at h
  rw [Int.cast_sub,Int.cast_one,x.coe_valMinAbs,Int.cast_sub,Int.cast_one] at g
  linarith only [h,g,show (radius x:ℝ)^2 = (x.valMinAbs:ℝ)^2 by
    unfold radius
    rcases x.valMinAbs.natAbs_eq with e|e
    · conv_rhs => rw [e,Int.cast_natCast]
    conv_rhs => rw [e,Int.cast_neg,Int.cast_natCast,neg_sq]]

theorem square_diff (x y : Site L) (j : Axis) :
    distanceSq (y+step L j) x + distanceSq (y-step L j) x ≤ 2*distanceSq y x + 2 := by
  have he := sum_le_sum (s:=univ) (f := fun i =>
    (radius ((y+step L j) i - x i):ℝ)^2 + (radius ((y-step L j) i - x i):ℝ)^2)
    (g:=fun i => 2*(radius (y i-x i):ℝ)^2 + if i=j then 2 else 0) (by
      intro i _
      by_cases h : i = j
      · subst i
        simp only [Pi.add_apply,Pi.sub_apply,step,Pi.single_eq_same,ite_true]
        rw [add_sub_right_comm,sub_right_comm]
        exact radius_diff _
      simp [step,h,two_mul])
  simpa only [distanceSq,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true] using he

theorem walk_msd {t : ℝ} (ht : 0 ≤ t) (x : Site L) :
    ∑ y, walk L t x y * separation x y ^ 2 ≤ 6*t := by
  let f (y : Site L) := -distanceSq y x
  have he (y) : (lap L *ᵥ f) y ≤ 6 := by
    have hh := sum_le_sum (s:=univ) fun j _ => square_diff x y j
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin,
      Nat.cast_ofNat] at hh
    rw [lap_vec]
    simp only [f,sum_add_distrib,sum_neg_distrib]
    linarith only [hh]
  have h := diffuse_low ht he x
  have hx : f x = 0 := by simp [f,distanceSq,radius]
  rw [hx] at h
  apply le_trans (b:=-diffuse t f x) _ (by linarith only [h])
  simp only [diffuse,mulVec,dotProduct,f,mul_neg,sum_neg_distrib,neg_neg]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (walk_nonneg ht x y)
  rw [sep_symm];exact sep_sq _ _

end Dilute
