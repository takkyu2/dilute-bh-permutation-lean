module

public import Gas.Directions
public import Gas.Jastrow
public import Gas.Remainder

/-!
# Factorization of the action on a Jastrow vector
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r : ℝ}

def jump (X : Config L N) (i : Fin N) (e : Dir) :=
  X + Pi.single i (shift L e)

theorem jump_eq (X : Config L N) (i : Fin N) (e : Dir) :
    jump X i e = Function.update X i (X i + shift L e) := by
  funext j
  by_cases h : j = i <;> simp [jump,h]

@[simp] theorem jump_rev (X : Config L N) (i : Fin N) (e : Dir) :
    jump (jump X i e) i (reverse e) = X := by
  simp [jump,Pi.single_neg]

def factor (g r : ℝ) (X : Config L N) (i : Fin N) (e : Dir) :=
  jastrow g r (jump X i e) / jastrow g r X

theorem factor_pos (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) (i : Fin N) (e : Dir) :
    0 < factor g r X i e := div_pos (jas_pos hg hr _) (jas_pos hg hr _)

@[simp] theorem factor_rev (g r : ℝ) (X : Config L N) (i : Fin N) (e : Dir) :
    factor g r (jump X i e) i (reverse e) = (factor g r X i e)⁻¹ := by
  rw [factor,jump_rev,factor,inv_div]

theorem factor_eq (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) (i : Fin N) (e : Dir) :
    factor g r X i e = ∏ j ∈ others i, (1+stepCost g r e (X i) (X j)) := by
  simp only [factor,jump_eq,stepCost,
    show ∀ x : ℝ, 1+(x-1)=x from fun _ => by ring,prod_div_distrib]
  rw [← neighboursProduct,← neighboursProduct,
    div_eq_div_iff (jas_pos hg hr _).ne' (neighbours_pos hg hr _ _ _).ne',
    jas_change hg hr,mul_comm]

theorem tier_dir (f : Config L N → ℝ) (X : Config L N) :
    (tier N (lap L) *ᵥ f) X = ∑ i, ∑ e : Dir, (f X - f (jump X i e)) := by
  rw [tier_vec]
  apply sum_congr rfl
  intro i _
  simpa only [mulVec,dotProduct,jump_eq,Function.update_eq_self] using
    lap_dir (X i) (fun x => f (Function.update X i x))

def payment (g r : ℝ) (X : Config L N) :=
  g * contact X + ∑ i, ∑ e : Dir, (1 - factor g r X i e)

theorem action_jas (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) :
    (pathGen L N g *ᵥ jastrow g r) X = payment g r X * jastrow g r X := by
  rw [pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,tier_dir,← contact_eq,
    payment,add_mul]
  simp only [sum_mul,factor,sub_mul,one_mul,div_mul_cancel₀ _ (jas_pos hg hr _).ne']

end Dilute
