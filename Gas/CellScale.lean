module

public import Gas.Cells

/-!
# Coarse cells exist eventually along every large-box experiment
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ}

variable {D h : ℝ}

theorem cells_exist (L : ℕ) (hd : 0 < D) (hh : 1 ≤ h)
    (hb : 12*(coreRadius D+2) ≤ side L/h) :
    ∃ p : Cells L, p.Fits D h := by
  have hp := zero_lt_one.trans_le hh
  have hr : 0 < coreRadius D := by unfold coreRadius;positivity
  let w := ⌊(coreRadius D+1)*h⌋₊ + 1
  have hw : 0 < w := Nat.succ_pos _
  have hl : (coreRadius D+1)*h < (w:ℝ) := by
    unfold w;rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _
  have hu : (w:ℝ) ≤ (coreRadius D+2)*h := by
    unfold w;rw [Nat.cast_add,Nat.cast_one];linarith only [hh,
      Nat.floor_le (by positivity : 0 ≤ (coreRadius D+1)*h)]
  have hx : 3*(4*w) ≤ L+3 := by
    have he : 3*(4*(w:ℝ)) ≤ (L:ℝ)+3 := by
      rw [le_div_iff₀ hp] at hb
      unfold side at hb
      linarith only [hu,hb]
    exact_mod_cast he
  let n := (L+3)/(4*w)-3
  have hn : n+3 = (L+3)/(4*w) := Nat.sub_add_cancel
    ((Nat.le_div_iff_mul_le (by omega : 0 < 4*w)).mpr hx)
  let g : Ruler L n := ⟨w,hw, by rw [hn]; exact Nat.div_mul_le_self _ _,by
    rw [hn,mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)⟩
  refine ⟨g.cells,g.fits ?_ ?_ hu⟩
  · exact lt_trans (by linarith only [hp] : coreRadius D*h < (coreRadius D+1)*h) hl
  exact le_trans (le_mul_of_one_le_left hp.le (by linarith : 1 ≤ coreRadius D+1)) hl.le

theorem Trial.cells (hd : 0 < D) :
    ∀ᶠ z in experiments D, ∃ p : Cells z.L, p.Fits D z.h := by
  filter_upwards [(box_grows D).eventually (eventually_ge_atTop (12*(coreRadius D+2)))] with z hz
  exact cells_exist _ hd (z.a.d1.trans z.a.h1) hz

namespace Cells.Fits
variable {p : Cells L} (a : p.Fits D h)
include a

theorem count_mass (hh : 0 < h) (N : ℕ) :
    volume p.n * cellMass L N h ≤ N := by
  have hr : 0 ≤ rho L N := div_nonneg (Nat.cast_nonneg _) (volume_pos _).le
  rw [← rho_volume L N,vol,vol,cellMass,mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (side_pos _).le hh.le) a.count 3) hr

theorem count_cells (hh : 1 ≤ h) :
    volume p.n ≤ side L ^ 3 := by
  rw [vol]
  exact pow_le_pow_left₀ (side_pos _).le
    ((le_mul_of_one_le_right (side_pos _).le hh).trans a.count) 3

end Cells.Fits

end Dilute
