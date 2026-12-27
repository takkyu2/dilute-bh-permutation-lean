module

public import BH.Insertion
public import Gas.Energy

/-!
# Vacuum and logarithmic partition increments
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

theorem sector_pos (L N : ℕ) (g β : ℝ) : 0 < sectorZ L N g β :=
  total_pos (ext_symm _ _ _) _

theorem sector_vacuum (L : ℕ) (g β : ℝ) :
    sectorZ L 0 g β = 1 := by
  have hz : H L 0 g = 0 := by
    ext X Y
    simp [H,contact]
  have he := norm_eq L 0 g β
  rw [order_eq] at he
  simp [totalMass,mass,hz,NormedSpace.exp_zero,Matrix.one_apply] at he
  exact he.symm

theorem add_one (L : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) :
    increment 0 g β (0 : Landscape L) ≤ 0 := by
  have h := ext_trial 1 g hb (0 : Landscape L)
  have hv : pot (extH 0 g (0 : Landscape L)) β = 0 := by
    rw [pot,← sectorZ,sector_vacuum,Real.log_one,neg_zero,zero_div]
  rw [increment,hv,sub_zero]
  simpa [trial] using h

theorem log_increment (L N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) :
    Real.log (sectorZ L N g β) - Real.log (sectorZ L (N+1) g β) =
      increment N g β (0 : Landscape L) * β := by
  unfold sectorZ increment pot
  field_simp
  ring

end Dilute
