module

public import Gas.Tangent

/-!
# Tag Laplacian and its discrete product rule
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev StepSet (k : ℕ) := Fin k × Dir

def slope (v : Config L N → ℝ) (X : Config L N) (a : StepSet N) :=
  v X - v (jump X a.1 a.2)

theorem free_action (v : Config L N → ℝ) (X : Config L N) :
    (pathGen L N 0 *ᵥ v) X = ∑ a, slope v X a := by
  rw [pathGen_tier,add_mulVec,Pi.add_apply,mulVec_diagonal,zero_mul,zero_mul,zero_add,
    tier_dir,Fintype.sum_prod_type]
  rfl

theorem slope_energy (v : Config L N → ℝ) (i : Fin N) :
    (∑ d : Dir, ∑ X, (v X - v (jump X i d))^2) =
      2 * ∑ X, ∑ d, v X * (v X - v (jump X i d)) := by
  let f (d : Dir) (X : Config L N) := v X * (v X - v (jump X i d))
  have he (d : Dir) (X : Config L N) :
      (v X - v (jump X i d))^2 = f d X + f (reverse d) (jump X i d) := by
    unfold f
    rw [jump_rev]
    ring
  simp only [he,sum_add_distrib,edge_flip,two_mul]
  rw [sum_comm (s := (univ : Finset Dir))]

theorem free_energy (v : Config L N → ℝ) :
    (∑ X, ∑ a, slope v X a ^ 2) = 2 * (v ⬝ᵥ pathGen L N 0 *ᵥ v) := by
  rw [sum_comm,Fintype.sum_prod_type,dotProduct]
  have h (X : Config L N) : (pathGen L N 0 *ᵥ v) X = ∑ i, ∑ d, (v X - v (jump X i d)) := by
    rw [free_action,Fintype.sum_prod_type];rfl
  simp only [slope,slope_energy,h,mul_sum]
  rw [sum_comm]

variable (e : Slots N k)

def slopeT (v : Config L N → ℝ) (X : Config L N) (a : StepSet k) :=
  v X - v (jump X (e (.inl a.1)) a.2)

theorem tagged_energy (v : Config L N → ℝ) :
    (∑ X, ∑ a, slopeT e v X a ^ 2) = 2 * (v ⬝ᵥ tagK L e *ᵥ v) := by
  rw [sum_comm,Fintype.sum_prod_type,dotProduct]
  simp only [slopeT,slope_energy,tagK_action,mul_sum]
  rw [sum_comm]

theorem tags_jump (X : Config L N) (i : Fin k) (d : Dir) :
    tags e (jump X (e (.inl i)) d) = jump (tags e X) i d := by
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [← asm_jump_left,tags_asm,tags_asm]

theorem rest_jump (X : Config L N) (i : Fin k) (d : Dir) :
    rest e (jump X (e (.inl i)) d) = rest e X := by
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [← asm_jump_left,rest_asm,rest_asm]

theorem fixed_jump (X : Config L N) (j : Fin (N-k)) (d : Dir) :
    tags e (jump X (e (.inr j)) d) = tags e X := by
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [← asm_jump_right,tags_asm,tags_asm]

theorem ad_action (g : ℝ) (f : Config L k → ℝ) (v : Config L N → ℝ) (X : Config L N) :
    (ad (pathGen L N g) (mark e f) *ᵥ v) X =
    ∑ a : StepSet k, slope f (tags e X) a * v (jump X (e (.inl a.1)) a.2) := by
  rw [ad,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,Pi.sub_apply,mark_apply,gen_split e,
    Fintype.sum_prod_type]
  simp only [add_mulVec,Pi.add_apply,mulVec_diagonal,tagK_action,core_action,
    mark_apply,tags_jump,fixed_jump,mul_add,mul_sum,slope]
  have ht (u w x y : ℝ) : u*x - w*y = u*(x-y) + (u-w)*y := by ring
  simp only [ht (f (tags e X)),sum_add_distrib,sub_self,zero_mul,add_zero]
  ring

end Dilute
