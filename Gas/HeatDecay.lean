module

public import Gas.HeatTilt
public import Gas.HeatPacket
public import Gas.Diffusion

/-!
# Off-diagonal upper estimates and a uniform local lower bound
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {R a t : ℝ}

theorem peak_half (L : ℕ) (ht : 0 ≤ t) (hp : 0 < R) (hr : R^2 ≤ 1+t)
    (hl : R ≤ side L) (x y : Site L) : walk L (t/2) x y ≤ 40/R^3 := by
  rcases le_total 2 R with h|h
  · apply (heat_peak L (half_pos hp) ((half_le_self hp.le).trans hl)
      (by nlinarith : (R/2)^2 ≤ t/2) x y).trans_eq
    ring
  have h1 : walk L (t/2) x y ≤ 1 := by
    exact (single_le_sum (f:=walk L (t/2) x) (fun _ _ => walk_nonneg (by positivity) _ _)
      (mem_univ _)).trans_eq (walk_row _ _)
  exact h1.trans ((le_div_iff₀ (pow_pos hp _)).mpr
    (by linarith only [pow_le_pow_left₀ hp.le h 3]))

theorem heat_decay (ht : 0 ≤ t) (hp : 0 < R) (hr : R^2 ≤ 1+t) (hl : R ≤ side L)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (ha'' : 2*a*R ≤ 1) (ht' : t ≤ R^2) (x y : Site L) :
    walk L t x y ≤ (100000/R^3)*Real.exp (-(a*separation x y)) := by
  let P := walk L (t/2)
  let f := fun u v : Site L => P u v * Real.exp (2*a*separation u v)
  have ht0 : 0 ≤ t/2 := by positivity
  have hR : 0 ≤ 40/R^3 := by positivity
  have h1 (u) : (∑ z, f u z) ≤ 6*3^3 := by
    have hh : 6*(2*a)^2*(t/2) ≤ 3 := by
      have h2 := pow_le_pow_left₀ (by positivity) ha'' 2
      rw [mul_pow] at h2
      linarith only [h2,mul_le_mul_of_nonneg_left ht' (sq_nonneg (2*a))]
    have he : Real.exp 3 ≤ 3^3 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
      have h3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      simpa [pow_succ,show (1:ℝ)+1+1=3 by norm_num] using pow_le_pow_left₀ (Real.exp_pos _).le h3 3
    exact (heat_tilt ht0 (show |2*a| ≤ 1 by rwa [abs_of_nonneg (by positivity)]) u).trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hh).trans he) (by norm_num))

  have h2 (z) : P x z*P z y * Real.exp (a*separation x y) ≤ 40/R^3 * (f x z + f y z) := by
    have h := mul_le_mul_of_nonneg_left (sep_triangle x z y) ha
    rw [sep_symm z y] at h
    have hx : 0 ≤ P x z := walk_nonneg ht0 _ _
    have hy : 0 ≤ P y z := walk_nonneg ht0 _ _
    have he : P z y = P y z := walk_symm _ _ _
    unfold f
    rw [he]
    rcases le_total (a*separation x z) (a*separation y z) with h'|h'
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg hx (Real.exp_pos _).le)) hR)
      rw [mul_assoc]
      exact mul_le_mul (peak_half L ht hp hr hl _ _) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [h,h'])) hy) (by positivity) hR
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hy (Real.exp_pos _).le)) hR)
    rw [mul_comm (P _ _),mul_assoc]
    exact mul_le_mul (peak_half L ht hp hr hl _ _) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h,h'])) hx) (by positivity) hR
  have he := sum_le_sum (s:=univ) fun z _ => h2 z
  rw [← sum_mul,← mul_sum,sum_add_distrib,← Matrix.mul_apply] at he
  unfold P at he
  rw [← walk_add,add_halves] at he
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add (h1 x) (h1 y)) hR).trans
    (by field_simp;norm_num))

def floorLocal (D A : ℝ) := (Real.exp (-(D*A)^2)/4)^3

theorem floorLocal_pos (D A : ℝ) : 0 < floorLocal D A := by unfold floorLocal;positivity

theorem walk_local {D h A : ℝ} (hh : 1 ≤ h) (ht : 250000 ≤ t) (ht' : t ≤ h^2)
    (htD : h^2 ≤ D^2*t) (ha : 1 ≤ A)
    {x y : Site L} (hx : separation x y ≤ A*h) : floorLocal D A/h^3 ≤ walk L t x y := by
  have hp : 0 < h := by linarith
  have ht0 : 0 < t := by linarith
  have he : 1/4/h ≤ skellam t 0 := by
    rw [div_le_iff₀ hp]
    exact (by norm_num : (1:ℝ)/4 ≤ 281/1000).trans ((central_band ht).1.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hp.le,ht'⟩) (skellam_nn ht0.le _)))
  have hb (i : Axis) : Real.exp (-(D*A)^2)/4/h ≤ periodic L t ((y-x) i) := by
    let z := (y-x) i
    have hz : (BH.radius z:ℝ) ≤ A*h := (Nat.cast_le.mpr (in_shell _ i)).trans
      ((sep_symm y x).le.trans hx)
    have hh' : 1 ≤ A*h := one_le_mul_of_one_le_of_one_le ha hh
    have hr : (BH.radius z:ℝ)+1 ≤ 2*(A*h) := by linarith
    have hf : -(D*A)^2 ≤ -(BH.radius z:ℝ)*(BH.radius z+1)/(4*t) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul hz hr (by positivity) (by linarith),
        mul_le_mul_of_nonneg_left htD (sq_nonneg A),mul_nonneg (sq_nonneg A) (sq_nonneg h)]
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul he (Real.exp_le_exp.mpr hf) (Real.exp_pos _).le (skellam_nn ht0.le _)).trans
        ((skellam_min ht0 (BH.radius z)).trans (periodic_lower ht0.le z)))
  rw [walk_product ht0.le,floorLocal,← div_pow]
  simpa only [prod_const,card_univ,Axis,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (f:=fun _ : Axis => Real.exp (-(D*A)^2)/4/h)
      (fun _ _ => by positivity) (fun i _ => hb i)

end Dilute
