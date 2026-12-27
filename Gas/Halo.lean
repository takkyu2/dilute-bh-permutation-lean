module

public import Gas.Layers
public import Gas.Soft
public import Gas.HeatDecay

/-!
# Exponentially localized soft tests
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def halo (R : ℝ) (x y : Site L) := Real.exp (-(separation x y/R))

variable {R h u : ℝ}

theorem halo_pos (R : ℝ) (x y : Site L) : 0 < halo R x y := Real.exp_pos _

theorem halo_le (hr : 0 ≤ R) (x y : Site L) : halo R x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sep_nn _ _) hr))

theorem halo_sum (hr : 1 ≤ R) (x : Site L) :
    (∑ y, halo R x y) ≤ 30000*R^3 := by
  have hp := zero_lt_one.trans_le hr
  have hh := cubic_layer univ (fun _ => 1) (separation x) (fun _ => zero_le_one) (sep_nn x)
    hp (A:=27*R^3) (by positivity) (by
      intro r h
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (spatial_card x (hr.trans h)).trans_eq (by field_simp))
  simp only [one_mul] at hh
  exact hh.trans (by linarith only [pow_pos hp 3])

theorem sep_delta (x y z : Site L) : |separation x y-separation x z| ≤ separation y z := by
  rw [abs_le]
  constructor
  · linarith only [sep_triangle x y z]
  linarith only [sep_triangle x z y,sep_symm y z]

theorem sep_forward (x : Site L) (i : Axis) : separation x (x+step L i) ≤ 1 := by
  rw [sep_symm,separation,add_sub_cancel_left]
  change ((univ.sup (fun j => radius (step L i j)):ℕ):ℝ) ≤ 1
  rw [Nat.cast_le_one]
  apply Finset.sup_le
  intro j _
  by_cases h : j = i
  · subst j
    simpa [step] using radius_nat L 1
  simp [step,h,radius]

theorem sep_backward (x : Site L) (i : Axis) : separation x (x-step L i) ≤ 1 := by
  rw [sep_symm]
  simpa using sep_forward (x-step L i) i

theorem halo_slope (hr : 1 ≤ R) (x : Site L) {y z : Site L} (hy : separation y z ≤ 1) :
    (halo R x y - halo R x z)^2 ≤ 4/R^2 * halo R x y := by
  have hp := zero_lt_one.trans_le hr
  let b := (separation x y-separation x z)/R
  have hb : |b| ≤ 1/R := by
    rw [show |b| = |separation x y-separation x z| / R from
      by unfold b;rw [abs_div,abs_of_pos hp]]
    exact div_le_div_of_nonneg_right ((sep_delta _ _ _).trans hy) hp.le
  have he := (Real.abs_exp_sub_one_le (hb.trans (div_le_self zero_le_one hr))).trans
    (mul_le_mul_of_nonneg_left hb zero_le_two)
  have hz : halo R x z = Real.exp b * halo R x y := by
    unfold halo b;rw [← Real.exp_add];congr 1;ring
  rw [sub_sq_comm,hz,← sub_one_mul,mul_pow]
  apply mul_le_mul _ (show halo R x y^2 ≤ halo R x y by
    rw [sq]; exact mul_le_of_le_one_right (halo_pos _ _ _).le (halo_le hp.le _ _))
    (sq_nonneg _) (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  exact hh.trans_eq (by ring)

theorem halo_soft (hr : 1 ≤ R) (hu : 2 ≤ R^2*u) (x : Site L) : Soft u (halo R x) := by
  have hp := zero_lt_one.trans_le hr
  refine ⟨fun _ => (halo_pos _ _ _).le,halo_le hp.le x,fun y => ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => add_le_add
    (halo_slope hr x (sep_forward y i)) (halo_slope hr x (sep_backward y i))
  rw [fgrad,neighbors_apply]
  simp only [sum_const,nsmul_eq_mul,Axis,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
  apply hh.trans
  have hd : 4/R^2 ≤ 2*u := (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hd (halo_pos R x y).le,
    mul_nonneg (show 0 ≤ 4/R^2 by positivity) (halo_pos R x y).le]

end Dilute
