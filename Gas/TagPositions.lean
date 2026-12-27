module

public import Gas.Ratio

/-!
# Position law in a partially symmetric trace
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} {g β D : ℝ} (e : Slots N k)

theorem positions_point (g β : ℝ) (X : Config L N) :
    (positions L N g β).pm X = (paths L N g β * sym L N) X X / sectorZ L N g β := by
  have h := positions_avg g β (fun Y => if Y=X then 1 else 0)
  rw [diagTrace,closure,stamped,← trace_mul_cycle] at h
  simp only [Law.avg,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  rw [h,sym]
  simp only [Matrix.trace,diag_apply,Matrix.mul_assoc,diagonal_mul,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]

theorem tagged_nn (hg : 0 ≤ g) (hb : 0 ≤ β) (X Y : Config L N) :
    0 ≤ (paths L N g β * bath L e) X Y :=
  sum_nonneg fun _ _ => mul_nonneg ((paths_sub hg hb).pos _ _) (bath_nn _ _ _)

def tagLaw (hg : 0 ≤ g) (hb : 0 ≤ β) : Law (Config L N) where
  pm X := (paths L N g β * bath L e) X X / tagZ L e g β
  nn X := div_nonneg (tagged_nn e hg hb X X) (tag_pos _ _ _ _).le
  mass := by
    rw [← sum_div]
    exact div_self (tag_pos _ _ _ _).ne'

theorem Regime.tag_point (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) (X : Config L N) :
    (tagLaw e a.repulsive a.warm.le).pm X ≤ tagCost D k *
      ((volume L^k)⁻¹ * (Dilute.positions L (N-k) g β).pm (rest e X)) := by
  have hz := sector_pos L (N-k) g β
  have h1 := sector_pos L N g β
  have h2 := tag_pos e L g β
  have hv := volume_pos L
  have hp := (Dilute.positions L (N-k) g β).nn (rest e X)
  have hd := a.pos
  have hw := heat_tags a.d1 a.time_heat (tags e X) (tags e X)
  have hm := a.remove_warm hl hb k
  have hx := hm.trans (mul_le_mul_of_nonneg_left (inner_lower e _ _ _) (Real.exp_pos _).le)
  refine (div_le_div_of_nonneg_right (partial_drop e a.repulsive a.warm X X) h2.le).trans ?_
  rw [← (eq_div_iff hz.ne').mp (positions_point g β (rest e X)),div_le_iff₀ h2]
  refine (mul_le_mul hw (mul_le_mul_of_nonneg_left hx hp) (mul_nonneg hp hz.le)
    (by positivity)).trans_eq ?_
  rw [tagCost,div_pow]
  ring

end Dilute
