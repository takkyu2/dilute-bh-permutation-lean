module

public import Gas.HeatPacket

/-!
# Spatial derivatives of a heat packet as dual heat averages
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {t M R : ℝ}

theorem heat_lap_upper (ht : 0 < t) {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M)
    (c : Site L) : ∑ x, walk L t c x * (lap L *ᵥ f) x ≤ 3*M/t := by
  change diffuse t (lap L *ᵥ f) c ≤ _
  rw [diffuse_lap,lap_vec]
  have hh := sum_le_sum (s:=univ) fun j _ => diffuse_curvature ht hf hu c j
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin,
    Nat.cast_ofNat] at hh
  rw [sum_add_distrib,mul_div_assoc]
  linarith only [hh]

theorem heat_lap_lower (ht : 0 < t) {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M)
    (c : Site L) : -(3*M/t) ≤ ∑ x, walk L t c x * (lap L *ᵥ f) x := by
  have hh := heat_lap_upper ht (f:= (M • (fun _ => 1)) - f)
    (fun x => by simpa using sub_nonneg.mpr (hu x)) (M:=M)
    (fun x => by simpa using sub_le_self M (hf x)) c
  simpa only [mulVec_sub,mulVec_smul,lap_zero,smul_zero,zero_sub,Pi.neg_apply,mul_neg,
    sum_neg_distrib,neg_le] using hh

theorem heat_grad_base (ht : 0 ≤ t) (f : Landscape L) (x : Site L) :
    t * fgrad (diffuse t f) x ≤ diffuse t (fun y => f y^2) x - diffuse t f x ^ 2 := by
  have hh (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      -diffuse (t-r) (fgrad (diffuse r f)) x ≤ -fgrad (diffuse t f) x := by
    have hp := sub_nonneg.mpr hr.2
    let u := diffuse r f
    suffices fgrad (diffuse (t-r) u) x ≤ diffuse (t-r) (fgrad u) x by
      unfold u at this
      rw [← diffuse_add,sub_add_cancel] at this
      exact neg_le_neg this
    have hd (v : Landscape L) (z) : fgrad v z =
        ∑ i : Axis, ((v (z+step L i)-v z)^2 + (v (z + -step L i)-v z)^2) := by
      rw [fgrad,neighbors_apply z (fun y => (v z - v y)^2)]
      exact sum_congr rfl fun i _ => by rw [sub_sq_comm,sub_sq_comm (v z),sub_eq_add_neg z]
    rw [hd]
    have he (a : Site L) :
        (diffuse (t-r) u (x+a)-diffuse (t-r) u x)^2 ≤
          diffuse (t-r) (fun z => (u (z+a)-u z)^2) x := by
      rw [← diff_step];exact diffuse_square hp _ _
    apply (sum_le_sum fun i _ => add_le_add (he (step L i)) (he (-step L i))).trans_eq
    simp only [diffuse,mulVec,dotProduct,← sum_add_distrib,← mul_add,hd]
    rw [sum_comm]
    simp only [mul_sum]
  have he := rate_cap ht (fun r => diffuse_energy t r f x) hh
  rw [sub_self,sub_zero,diffuse_zero,diffuse_zero] at he
  linarith only [he]

theorem heat_grad (ht : 0 ≤ t) {f : Landscape L} (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M)
    (c : Site L) : t * fgrad (diffuse t f) c ≤ M * diffuse t f c := by
  have hh := diffuse_mono ht (f := fun y => f y^2) (g := fun y => M*f y)
    (fun y => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu y) (hf y)) c
  rw [diffuse_constant] at hh
  linarith only [hh,heat_grad_base ht f c,sq_nonneg (diffuse t f c)]

theorem heat_profile_grad (hR : 0 < R) (hl : R ≤ side L) (c x : Site L) :
    R^2 * fgrad (walk L (R^2) c) x ≤ 80/R^3 * walk L (R^2) c x := by
  let t := R^2/2
  have hh := heat_grad (show 0 ≤ t by unfold t;positivity) (f:=walk L t c)
    (walk_nonneg (by unfold t; positivity) c)
    (heat_peak L (half_pos hR) ((half_le_self hR.le).trans hl)
      (by unfold t; nlinarith only [sq_nonneg R]) c) x
  have he : diffuse t (walk L t c) = walk L (R^2) c := by
    ext z
    rw [show R^2 = t+t from (add_halves _).symm,walk_add,Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by
      change walk L t z y * _ = _
      rw [walk_symm t z y,mul_comm]
  rw [he] at hh
  unfold t at hh
  rw [show (5:ℝ)/(R/2)^3 = 40/R^3 by ring] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Dilute
