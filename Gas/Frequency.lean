module

public import Gas.Fourier

/-!
# Bounds for the spectrum, including even sides and the Nyquist point
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

def radius (k : CircleIndex L) : ℕ := k.valMinAbs.natAbs

@[simp] theorem radius_zero (k : CircleIndex L) : radius k = 0 ↔ k = 0 := by
  simp [radius]

theorem radius_le (k : CircleIndex L) : radius k ≤ (L+3)/2 :=
  ZMod.natAbs_valMinAbs_le k

theorem oneE_cast (k : ℤ) :
    oneE (L := L) k = 4 * Real.sin (Real.pi * k / side L)^2 := by
  have h : ZMod.stdAddChar (k : CircleIndex L) =
      Complex.exp (↑(2 * (Real.pi * k / side L)) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    unfold side
    push_cast
    congr 1
    ring
  rw [oneE,h,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (Real.pi * k / side L)]

theorem oneE_radius (k : CircleIndex L) :
    oneE k = 4 * Real.sin (Real.pi * radius k / side L)^2 := by
  conv_lhs => rw [← k.coe_valMinAbs,oneE_cast]
  rcases k.valMinAbs.natAbs_eq with h | h
  · rw [h, Int.cast_natCast]; rfl
  rw [h, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, Real.sin_neg, neg_sq]
  rfl

theorem oneE_lower (k : CircleIndex L) :
    16 * (radius k : ℝ)^2 / side L^2 ≤ oneE k := by
  have hl := side_pos L
  have hk : (radius k : ℝ) * 2 ≤ side L := by
    have h := Nat.le_div_iff_mul_le (show 0 < 2 by decide) |>.mp (radius_le k)
    unfold side
    exact_mod_cast h
  have ha : Real.pi * radius k / side L ≤ Real.pi/2 := by
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  have hb := Real.mul_le_sin (by positivity) ha
  have hf := pow_le_pow_left₀ (by positivity) hb 2
  rw [oneE_radius]
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4))
  have hp := Real.pi_pos
  field_simp
  exact le_of_eq (by ring)

theorem oneE_nn (k : CircleIndex L) : 0 ≤ oneE k := (by positivity : (0:ℝ) ≤
    16 * (radius k : ℝ)^2 / side L^2).trans (oneE_lower k)

theorem eig_nn (p : Site L) : 0 ≤ eig p := sum_nonneg fun _ _ => oneE_nn _

@[simp] theorem eig_zero (L : ℕ) : eig (0 : Site L) = 0 := by simp [eig,oneE]

theorem eig_lower (p : Site L) (a : Fin 3) :
    16 * (radius (p a) : ℝ)^2 / side L^2 ≤ eig p :=
  (oneE_lower _).trans (single_le_sum (f := fun i => oneE (p i))
    (fun _ _ => oneE_nn _) (mem_univ a))

theorem eig_gap {p : Site L} (hp : p ≠ 0) : 16 / side L^2 ≤ eig p := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hp
  have hr : 1 ≤ radius (p a) := Nat.one_le_iff_ne_zero.mpr (mt (radius_zero _).mp ha)
  have hr' : (1:ℝ) ≤ radius (p a) := by exact_mod_cast hr
  exact (div_le_div_of_nonneg_right (by nlinarith only [hr']) (sq_nonneg _)).trans (eig_lower p a)

theorem eig_pos {p : Site L} (hp : p ≠ 0) : 0 < eig p :=
  lt_of_lt_of_le (by have := side_pos L; positivity) (eig_gap hp)

theorem weight_anti {u v e : ℝ} (he : 0 ≤ e) (h : u ≤ v) : weight e v ≤ weight e u :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) he)

def shell (p : Site L) : ℕ := univ.sup fun a => radius (p a)

theorem in_shell (p : Site L) (a : Fin 3) : radius (p a) ≤ shell p :=
  le_sup (f := fun i => radius (p i)) (mem_univ a)

theorem shell_le (p : Site L) : shell p ≤ (L+3)/2 :=
  Finset.sup_le fun _ _ => radius_le _

@[simp] theorem shell_eq_zero (p : Site L) : shell p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext a
    exact (radius_zero _).mp (Nat.eq_zero_of_le_zero ((in_shell p a).trans_eq h))
  rintro rfl
  simp [shell,radius]

theorem shell_lower (p : Site L) : 16 * (shell p : ℝ)^2 / side L^2 ≤ eig p := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty
    (fun i => radius (p i))
  rw [shell, ha]
  exact eig_lower _ _

/-- Sum over fibres of an integer-valued statistic, keeping the endpoint. -/
theorem by_level {α : Type} [Fintype α] (r : α → ℕ) (m : ℕ)
    (hr : ∀ x, r x ≤ m) (f : α → ℝ) :
    ∑ x, f x = (∑ x with r x = 0, f x) +
      ∑ j ∈ range m, ∑ x with r x = j+1, f x := by
  have he := sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := range (m+1))
    (g := r) (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (hr x))) f
  rw [← he, sum_range_succ', add_comm]

theorem level_one (L j : ℕ) :
    #{k : CircleIndex L | radius k = j} ≤ 2 := by
  by_cases h : ∃ k : CircleIndex L, radius k = j
  · obtain ⟨k,rfl⟩ := h
    have hs : (univ.filter fun y : CircleIndex L => radius y = radius k) ⊆ {k,-k} := by
      intro y hy
      have he := (mem_filter.mp hy).2
      simpa only [mem_insert,mem_singleton] using
        (ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp he)
    exact (card_le_card hs).trans (by simpa using card_insert_le k ({-k} : Finset _))
  push Not at h
  simp [h]


def cubeZ (m : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(m : ℤ)) m

theorem cubeZ_mem (p : Fin 3 → ℤ) (m : ℕ) :
    p ∈ cubeZ m ↔ ∀ a, (p a).natAbs ≤ m := by
  simp only [cubeZ,Fintype.mem_piFinset, mem_Icc]
  exact forall_congr' fun a => by omega

theorem cubeZ_card (m : ℕ) : (cubeZ m).card = (2*m+1)^3 := by
  have h : (Icc (-(m:ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc]; omega
  simp [cubeZ,Fintype.card_piFinset,h]

theorem shell_count (L j : ℕ) :
    #{p : Site L | shell p = j + 1} ≤ 26 * (j + 1)^2 := by
  let f (p : Site L) (a : Fin 3) := (p a).valMinAbs
  have hi : Function.Injective f := fun _ _ h => funext fun a =>
    ZMod.injective_valMinAbs (congrFun h a)
  have hm (p : Site L) (m : ℕ) : f p ∈ cubeZ m ↔ shell p ≤ m := by
    rw [cubeZ_mem]
    exact ⟨fun h => Finset.sup_le (fun i _ => h i), fun h i => (in_shell p i).trans h⟩
  have hs : cubeZ j ⊆ cubeZ (j+1) := by
    intro x hx
    rw [cubeZ_mem] at *
    exact fun a => (hx a).trans (Nat.le_succ j)
  have hc : #{p : Site L | shell p = j + 1} ≤ (cubeZ (j+1) \ cubeZ j).card := by
    refine card_le_card_of_injOn f ?_ hi.injOn
    intro x hx
    simp only [mem_coe,mem_filter] at hx ⊢
    exact Finset.mem_sdiff.mpr ⟨(hm _ _).mpr hx.2.le, fun hj =>
        (Nat.not_succ_le_self j) (hx.2.ge.trans ((hm x j).mp hj))⟩
  rw [card_sdiff_of_subset hs,cubeZ_card,cubeZ_card] at hc
  apply hc.trans
  rw [Nat.sub_le_iff_le_add]
  nlinarith [Nat.zero_le j]


theorem axis_bound {t q : ℝ} (ht : 8 ≤ t * (16 / side L ^ 2))
    (hq : Real.exp (-8) ≤ q) (hq' : q < 1) :
    ∑ k : CircleIndex L, weight (oneE k) t ≤ 1 + 2*q/(1-q) := by
  let m := (L+3)/2
  have hqp := (Real.exp_pos _).le.trans hq
  have ht0 : 0 ≤ t := by
    have h := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) ht
    exact (pos_of_mul_pos_left h (by positivity)).le
  have hle {j : ℕ} {k : CircleIndex L} (hr : radius k = j+1) :
      weight (oneE k) t ≤ q^(j+1) := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hq _)
    rw [weight, ← Real.exp_nat_mul, Real.exp_le_exp]
    have h := oneE_lower k
    rw [hr] at h
    have hj : (1:ℝ) ≤ ((j+1 : ℕ) : ℝ) := by simp
    have hu := mul_le_mul_of_nonneg_left h ht0
    have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ ((j+1:ℕ) : ℝ)^2 by positivity)
    rw [show t * (16 * ((j+1:ℕ):ℝ)^2 / side L^2) =
        t * (16 / side L^2) * ((j+1:ℕ):ℝ)^2 by ring] at hu
    nlinarith only [hu,hv,hj]
  rw [by_level radius m radius_le]
  have hz : (∑ k : CircleIndex L with radius k = 0, weight (oneE k) t) = 1 := by
    simp [sum_filter,oneE,weight]
  rw [hz]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ range m, 2 * q^(j+1) := by
      refine sum_le_sum fun j _ => ?_
      apply (sum_le_sum fun k hk => hle (mem_filter.mp hk).2).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast level_one L (j+1)) (by positivity)
    _ = 2*q * ∑ j ∈ range m, q^j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_succ']; ring
    _ ≤ _ := by
      rw [le_div_iff₀ (sub_pos.mpr hq'),mul_assoc,geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem decay8 : Real.exp (-8) ≤ 1/2900 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.71:ℝ))
    (show 2.71 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 8
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

theorem trace_half {t : ℝ} (ht : side L ^ 2 / 2 ≤ t) : traceOne L t ≤ 1.003 := by
  have hs := side_pos L
  have hb : 8 ≤ t * (16 / side L ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have h := axis_bound hb decay8 (by norm_num)
  rw [trace_product]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => (weight_pos _ _).le) h 3).trans
  norm_num

theorem mix_half {t : ℝ} (ht : side L ^ 2 / 2 ≤ t) (x y : Site L) :
    0.997 ≤ volume L * walk L t x y ∧ volume L * walk L t x y ≤ 1.003 := by
  have h := abs_le.mp (walk_dev t x y)
  constructor <;> linarith [trace_half ht]

end Dilute
