module

public import Gas.DetTilt

/-!
# The determinant under a simultaneous change at a single vertex
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def outer (x y : α → ℝ) : Matrix α α ℝ := Matrix.of fun i j => x i * y j

theorem one_outer (x y : α → ℝ) : (1 + outer x y).det = 1 + y ⬝ᵥ x := by
  let X : Matrix α Unit ℝ := Matrix.of fun i _ => x i
  let Y : Matrix Unit α ℝ := Matrix.of fun _ j => y j
  have he : outer x y = X * Y := by ext; simp [X,Y,Matrix.mul_apply,outer]
  rw [he,det_one_add_mul_comm,det_unique]
  simp [X,Y,Matrix.mul_apply,dotProduct]

theorem det_outer (A : Matrix α α ℝ) (x y : α → ℝ) :
    (A + outer (A *ᵥ x) y).det = A.det * (1 + y ⬝ᵥ x) := by
  have he : A + outer (A *ᵥ x) y = A * (1 + outer x y) := by
    rw [mul_add,mul_one]
    ext i j
    simp [outer,mulVec,dotProduct,Matrix.mul_apply,sum_mul,mul_assoc]
  rw [he,det_mul,one_outer]

omit [DecidableEq α] in
theorem outer_vec (x y z : α → ℝ) (i : α) :
    (outer x y *ᵥ z) i = x i * (y ⬝ᵥ z) := by
  simp [outer,mulVec,dotProduct,mul_sum,mul_assoc]

variable (c : α → V) (D : Finset α)
def pulse (v : V) (i : α) := flag (i ∈ pool c D v)

omit [Fintype α] [Fintype V] in
theorem killed_change (π : Equiv.Perm α) (q : V → ℝ) (v : V) (r : ℝ) :
    killed c D π (Function.update q v r) =
      killed c D π q + outer (pulse c D v) ((r-q v) • averageRow c D π v) := by
  ext i j
  by_cases hi : i ∈ D
  · by_cases h : c i = v
    · simp [killed,pick_apply,pulse,flag,in_pool,outer,hi,h]; ring
    simp [killed,pick_apply,pulse,flag,in_pool,outer,hi,h]
  simp [killed,pick_apply,pulse,flag,in_pool,outer,hi]

end Dilute.Route
