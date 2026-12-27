module

public import Gas.SplitGen

/-!
# Traces with named particles at bounded diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} {g β D t : ℝ} (e : Slots N k)

theorem heat_tags (hd : 1 ≤ D) (ht : side L^2 / (4*D) ≤ t) (U V : Config L k) :
    liftAll k (walk L t) U V ≤ ((6*D)^3 / volume L)^k := by
  have hs := side_pos L
  have hp : 0 < D := zero_lt_one.trans_le hd
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  simpa only [liftAll,tens,of_apply,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => walk_nonneg ht' (U i) (V i))
      (fun i _ => heat_ceiling hd ht (U i) (V i))

theorem heat_trace (k : ℕ) (hd : 1 ≤ D) (ht : side L^2 / (4*D) ≤ t) :
    (liftAll k (walk L t)).trace ≤ ((6*D)^3)^k := by
  refine (sum_le_sum fun U _ => heat_tags hd ht U U).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,card_config,div_pow,mul_div_cancel₀ _
    (pow_ne_zero _ (volume_pos L).ne')]

theorem partial_drop (hg : 0 ≤ g) (ht : 0 < t) (X Y : Config L N) :
    (paths L N g t * bath L e) X Y ≤
      liftAll k (walk L t) (tags e X) (tags e Y) *
        (paths L (N-k) g t * sym L (N-k)) (rest e X) (rest e Y) := by
  have hh : (paths L N g t * bath L e) X Y ≤
      (box e (liftAll k (walk L t)) (paths L (N-k) g t) * bath L e) X Y :=
    sum_le_sum fun Z _ => mul_le_mul_of_nonneg_right (paths_drop e hg ht X Z) (bath_nn e Z Y)
  rwa [bath,box_mul,Matrix.mul_one,box_apply] at hh

theorem Regime.half_time (a : Regime L N g β D) : side L^2/(4*D) ≤ β/2 := by
  rw [div_le_iff₀ (by have := a.pos;positivity)]
  linarith only [a.time,sq_nonneg (side L)]

theorem Regime.remove_warm (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) (k : ℕ) :
    sectorZ L (N-k) g β ≤ Real.exp (k*D^39) * sectorZ L N g β := by
  have h := a.remove hl k
  rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),mul_comm (sectorZ _ _ _ _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sector_pos _ _ _ _).le)
  have := a.pos
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (k:ℝ)*(D^38/side L^2))).trans_eq ?_
  have := side_pos L
  field_simp

def tagCost (D : ℝ) (k : ℕ) := ((6*D)^3)^k * Real.exp (k*D^39)

theorem tagCost_one (hd : 1 ≤ D) (k : ℕ) : 1 ≤ tagCost D k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by linarith)))
    (Real.one_le_exp (by have : 0 ≤ D := zero_le_one.trans hd; positivity))


theorem tag_drop (hg : 0 ≤ g) (ht : 0 < t) :
    tagZ L e g t ≤ (liftAll k (walk L t)).trace * sectorZ L (N-k) g t := by
  refine (sum_le_sum fun X _ => partial_drop e hg ht X X).trans_eq ?_
  rw [sum_split e (fun U => liftAll k (walk L t) U U)
    (fun V => (paths L (N-k) g t * sym L (N-k)) V V),← sym_paths]
  rfl

theorem Regime.time_heat (a : Regime L N g β D) : side L^2/(4*D) ≤ β :=
  a.half_time.trans (half_le_self a.warm.le)

theorem Regime.tag_upper (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hb : β ≤ D*side L^2) :
    tagZ L e g β ≤ tagCost D k * sectorZ L N g β := by
  have := a.pos
  refine (tag_drop e a.repulsive a.warm).trans ?_
  exact (mul_le_mul (heat_trace k a.d1 a.time_heat) (a.remove_warm hl hb k)
    (sector_pos _ _ _ _).le (by positivity)).trans_eq (mul_assoc _ _ _).symm

end Dilute
