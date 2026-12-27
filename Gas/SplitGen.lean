module

public import Gas.ThermalBox
public import Gas.Invariant

/-!
# Tag kinetic energy, bath Hamiltonian and residual interaction
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} (e : Slots N k)

def tagK (L : ℕ) (e : Slots N k) := box e (pathGen L k 0) 1

def core (L : ℕ) (e : Slots N k) (g : ℝ) := box e 1 (pathGen L (N-k) g)

def touch (e : Slots N k) (g : ℝ) (X : Config L N) := g*(pairs (pack X) - pairs (pack (rest e X)))

theorem touch_nn {g : ℝ} (hg : 0 ≤ g) (X : Config L N) : 0 ≤ touch e g X :=
  mul_nonneg hg (sub_nonneg.mpr (rest_pairs e X))

theorem asm_jump_left (X : Config L k) (Y : Config L (N-k)) (i : Fin k) (d : Dir) :
    assemble L e (jump X i d,Y) = jump (assemble L e (X,Y)) (e (.inl i)) d := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl a =>
    by_cases h : a=i <;> simp [assemble_apply,jump,h]
  | inr a => simp [assemble_apply,jump]

theorem asm_jump_right (X : Config L k) (Y : Config L (N-k)) (i : Fin (N-k)) (d : Dir) :
    assemble L e (X,jump Y i d) = jump (assemble L e (X,Y)) (e (.inr i)) d := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inr a =>
    by_cases h : a=i <;> simp [assemble_apply,jump,h]
  | inl a => simp [assemble_apply,jump]

theorem tagK_action (f : Config L N → ℝ) (Z : Config L N) :
    (tagK L e *ᵥ f) Z = ∑ i, ∑ d, (f Z - f (jump Z (e (.inl i)) d)) := by
  obtain ⟨⟨X,Y⟩,rfl⟩ := (assemble L e).surjective Z
  simp only [tagK,box_left,pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,
    zero_mul,zero_add,tier_dir,asm_jump_left]

theorem core_action (g : ℝ) (f : Config L N → ℝ) (Z : Config L N) :
    (core L e g *ᵥ f) Z = g*pairs (pack (rest e Z))*f Z +
      ∑ i, ∑ d, (f Z - f (jump Z (e (.inr i)) d)) := by
  obtain ⟨⟨X,Y⟩,rfl⟩ := (assemble L e).surjective Z
  simp only [core,box_right,pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,
    tier_dir,asm_jump_right,rest_asm]

theorem gen_split (L : ℕ) (g : ℝ) :
    pathGen L N g = tagK L e + core L e g + diagonal (touch e g) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext X
  simp only [pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,tier_dir,
    tagK_action,core_action,touch]
  conv_lhs => rhs; rw [sum_slots e]
  ring

end Dilute
