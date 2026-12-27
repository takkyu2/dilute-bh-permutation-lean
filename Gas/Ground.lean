module

public import Gas.Moves

/-!
# A directed-edge identity, retaining the full nonnegative remainder
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r : ℝ}

def remEdge (g r : ℝ) (v : Config L N → ℝ) (i : Fin N) (e : Dir) (X : Config L N) :=
  (v (jump X i e) - factor g r X i e * v X)^2 / factor g r X i e

def remEnergy (g r : ℝ) (v : Config L N → ℝ) :=
  (∑ i, ∑ e, ∑ X, remEdge g r v i e X)/2

theorem remEdge_nn (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (v : Config L N → ℝ)
    (i : Fin N) (e : Dir) (X : Config L N) :
    0 ≤ remEdge g r v i e X :=
  div_nonneg (sq_nonneg _) (factor_pos hg hr _ _ _).le

theorem edge_flip (i : Fin N) (f : Dir → Config L N → ℝ) :
    (∑ e, ∑ X, f (reverse e) (jump X i e)) = ∑ e, ∑ X, f e X := by
  refine Fintype.sum_equiv reverse _ _ fun e => ?_
  exact sum_shift (f (reverse e)) _

theorem remEdge_sum (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (v : Config L N → ℝ) (i : Fin N) :
    (∑ e, ∑ X, remEdge g r v i e X) =
      2 * ∑ X, ∑ e, (factor g r X i e * v X^2 - v X * v (jump X i e)) := by
  let f (e) (X : Config L N) := factor g r X i e * v X^2 - v X * v (jump X i e)
  have he (e X) : remEdge g r v i e X = f e X + f (reverse e) (jump X i e) := by
    unfold f remEdge
    rw [factor_rev,jump_rev]
    have hp := factor_pos hg hr X i e
    field_simp
    ring
  simp only [he,sum_add_distrib,edge_flip]
  rw [two_mul,sum_comm (s := (univ : Finset (Config L N)))]

theorem ground (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (v : Config L N → ℝ) :
    v ⬝ᵥ pathGen L N g *ᵥ v = (∑ X, payment g r X * v X ^ 2) + remEnergy g r v := by
  rw [pathGen_tier,dotProduct,remEnergy]
  simp only [add_mulVec,Pi.add_apply,mulVec_diagonal,tier_dir,remEdge_sum hg hr,← contact_eq,
    ← mul_sum]
  rw [mul_div_cancel_left₀ _ two_ne_zero,sum_comm (t := (univ : Finset (Config L N))),
    ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  simp only [payment,add_mul,mul_add,sum_mul,mul_sum]
  rw [add_assoc]
  congr 1
  · ring
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Dilute
