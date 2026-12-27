module

public import Gas.Heat
public import Gas.Positions

/-!
# Two-sided heat kernel control below the full box diffusion time
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D t : ℝ}

def heatFloor (D : ℝ) := (Real.exp (-D)/4)^3

theorem heatFloor_pos (D : ℝ) : 0 < heatFloor D := by unfold heatFloor;positivity

theorem window_large (hd : 4096 ≤ D) (hl : 2*D^4 ≤ side L) :
    250000 ≤ window L D := by
  have hp : 0 < D := by linarith
  have h : D ≤ D^4 := le_self_pow₀ (by linarith) (by decide)
  have h' : 1000000 ≤ D^4 :=
    le_trans (by norm_num : (1000000:ℝ) ≤ 4096^4) (pow_le_pow_left₀ (by norm_num) hd _)
  rw [window,le_div_iff₀ (by positivity)]
  nlinarith only [hl,h,h',mul_le_mul h h' (by norm_num) (by positivity),
    pow_le_pow_left₀ (by positivity) hl 2]

theorem period_floor (hd : 4096 ≤ D) (hl : 2*D^4 ≤ side L)
    (ht : window L D ≤ t) (hu : t ≤ side L^2) (z : CircleIndex L) :
    Real.exp (-D)/4/side L ≤ periodic L t z := by
  have hp : 0 < D := by linarith
  have hs := side_pos L
  have hb := (window_large hd hl).trans ht
  have ht' : 0 < t := by linarith
  have hq : Real.sqrt t ≤ side L := (Real.sqrt_le_iff.mpr ⟨hs.le,hu⟩)
  have h0 : 1/4/side L ≤ skellam t 0 := by
    rw [div_le_iff₀ hs]
    exact (by norm_num : (1:ℝ)/4 ≤ 281/1000).trans ((central_band hb).1.trans
      (mul_le_mul_of_nonneg_left hq (skellam_nn ht'.le _)))
  have hz : 2*(BH.radius z : ℝ) ≤ side L := by
    unfold side
    exact_mod_cast BH.radius_bound z
  have hr : (BH.radius z : ℝ)+1 ≤ side L := by
    have : 3 ≤ side L := by unfold side; linarith [Nat.cast_nonneg (α := ℝ) L]
    linarith
  have he : -D ≤ -(BH.radius z:ℝ)*(BH.radius z+1)/(4*t) := by
    rw [le_div_iff₀ (by positivity)]
    rw [window,div_le_iff₀ (by positivity)] at ht
    linarith only [ht,mul_le_mul (le_trans (by linarith : (BH.radius z:ℝ) ≤ BH.radius z+1)
      hr) hr (by positivity) hs.le]
  refine le_trans ?_ ((skellam_min ht' (BH.radius z)).trans (periodic_lower ht'.le _))
  refine le_trans ?_ (mul_le_mul h0 (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (skellam_nn ht'.le _))
  exact le_of_eq (by ring)

theorem heat_floor (hd : 4096 ≤ D) (hl : 2*D^4 ≤ side L)
    (ht : window L D ≤ t) (hu : t ≤ side L^2) (x y : Site L) :
    heatFloor D / volume L ≤ walk L t x y := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 250000)
    ((window_large hd hl).trans ht)
  rw [walk_product hp.le,vol,heatFloor,← div_pow]
  have hs := side_pos L
  simpa only [prod_const,card_univ,Axis,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (f := fun _ : Axis => Real.exp (-D)/4/side L)
      (fun _ _ => by positivity) (fun j _ => period_floor hd hl ht hu ((y-x) j))

structure Span (L n : ℕ) (t D : ℝ) : Prop where
  big : 4096 ≤ D
  large : 2*D^4 ≤ side L
  pos : 0 < t
  fine : t ≤ 1/16
  width : n*t = window L D

end Dilute
