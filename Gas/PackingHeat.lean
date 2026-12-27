module

public import Gas.Packing
public import Gas.Halo

/-!
# Heat fields of locally sparse endpoint sets
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {ι : Type} {I : Finset ι} {X : ι → Site L} {d J R r v h A : ℝ}

theorem Sparse.shell_count (a : Sparse I X d J) (hj : 0 ≤ J) (hd : 1 ≤ d)
    (hl : d ≤ side L) (hR : 0 < R) (hr : R ≤ r) (c : Site L) :
    ((nearby I X c r).card:ℝ) ≤ 2000*J*(1+(R/d)^3)*(r/R)^3 := by
  have hp := zero_lt_one.trans_le hd
  have hq : 0 ≤ 2000*J := by positivity
  rcases le_total d r with ht|ht
  · apply (a.count hj hd hl c ht).trans
    have hv : 2000*J*(r/d)^3 = 2000*J*(R/d)^3*(r/R)^3 := by field_simp
    rw [hv]
    have := hR.trans_le hr
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have hm : nearby I X c r ⊆ nearby I X c d := fun _ hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans ht⟩
  apply (Nat.cast_le.mpr (card_le_card hm)).trans
  apply (a.count hj hd hl c le_rfl).trans
  rw [div_self hp.ne',one_pow,mul_one]
  rw [mul_assoc]
  exact le_mul_of_one_le_right hq (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ ((le_div_iff₀ hR).mpr (by simpa using hr))))

theorem Sparse.halo (a : Sparse I X d J) (hj : 0 ≤ J) (hd : 1 ≤ d)
    (hl : d ≤ side L) (hR : 0 < R) (c : Site L) :
    (∑ i ∈ I, Dilute.halo R c (X i)) ≤ 2048000*J*(1+(R/d)^3) := by
  have hp := zero_lt_one.trans_le hd
  have he := cubic_layer I (fun _ => 1) (fun i => separation c (X i)) (fun _ => zero_le_one)
    (fun _ => sep_nn _ _) hR (A:=2000*J*(1+(R/d)^3)) (by positivity)
    (fun r hr => by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact a.shell_count hj hd hl hR hr c)
  simp only [one_mul] at he
  exact he.trans_eq (by ring)

theorem halo_split (hR : 0 < R) (hr : R ≤ h) {c x : Site L}
    (hc : separation c x ≤ A*h) (y : Site L) :
    halo (2*R) x y ≤ Real.exp (A/3) * halo (3*h) c y * halo (6*R) y x := by
  have hh := hR.trans_le hr
  rw [halo,halo,halo,sep_symm y x,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h1 : separation c y ≤ A*h + separation x y :=
    (sep_triangle c x y).trans (add_le_add_left hc _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 hR.le,
    mul_le_mul_of_nonneg_right hr (sep_nn x y)]

theorem Sparse.profile (a : Sparse I X d J) (hj : 0 ≤ J) (hd : 1 ≤ d)
    (hl : d ≤ side L) (hR : 0 < R) (hr : R ≤ h) {c : Site L}
    (hc : ∀ i ∈ I, separation c (X i) ≤ A*h) (y : Site L) :
    (∑ i ∈ I, (100000/R^3)*Dilute.halo (2*R) (X i) y) ≤
      (10^14*J*Real.exp (A/3))*(1/d^3+1/R^3)*Dilute.halo (3*h) c y := by
  have hp := zero_lt_one.trans_le hd
  have he := sum_le_sum (s:=I) fun i hi => halo_split hR hr (hc i hi) y
  rw [← mul_sum] at he
  rw [← mul_sum]
  have ht := halo_pos (3*h) c y
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (a.halo hj hd hl (show 0 < 6*R by positivity) y) (mul_nonneg (Real.exp_pos _).le ht.le)))
    (by positivity))
  field_simp
  linarith only [mul_nonneg hj
      (pow_nonneg hp.le 3),
    mul_nonneg hj
      (pow_nonneg hR.le 3)]

end Dilute
