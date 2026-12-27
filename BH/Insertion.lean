module

public import BH.Sectors

/-!
# A translated creation operator
-/

@[expose] public section
noncomputable section

/-!
## Canonical free energy increments from a translated creation operator
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def insertCube (N n : ℕ) (a : Site L) : Matrix (Fock L (N+1)) (Fock L N) ℝ :=
  ∑ x ∈ cube L n, (ann N (x+a))ᵀ

theorem insert_forward (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp N g β w ((insertCube N n a)ᵀ * insertCube N n a)) =
    sweep n (offer N g β w) := by
  rw [sweep_translate]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,
    map_sum,offer_eq]

theorem insert_reverse (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp (N+1) g β w (insertCube N n a * (insertCube N n a)ᵀ)) =
    sweep n (oneBody (N+1) g β w) := by
  rw [sweep_translate]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,
    map_sum,cre_ann,oneBody]
  exact sum_congr rfl fun _ _ => sum_comm

theorem insert_cost (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp N g β w ((insertCube N n a)ᵀ *
      (extH (N+1) g w * insertCube N n a - insertCube N n a * extH N g w))) =
    sweep n (oneCost N g β w) := by
  rw [sweep_translate]
  have he (a : Site L) : extH (N+1) g w * insertCube N n a - insertCube N n a * extH N g w =
      ∑ x ∈ cube L n, (changeOne N g w (x+a))ᵀ := by
    rw [insertCube,Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib]
    simp only [change_transpose]
  simp_rw [he]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,map_sum,
    oneCost]

def increment (N : ℕ) (g β : ℝ) (w : Landscape L) :=
  pot (extH (N+1) g w) β - pot (extH N g w) β

theorem insertion (N n : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (w : Landscape L) :
    (1 + β * increment N g β w) * sweep n (offer N g β w) ≤
    β * sweep n (oneCost N g β w) + sweep n (oneBody (N+1) g β w) := by
  rw [← insert_forward, ← insert_cost, ← insert_reverse, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hi := Gibbs_change (ext_symm N g w) (ext_symm (N+1) g w) (insertCube N n a) hb
    (increment N g β w)
  rw [show increment N g β w + pot (extH N g w) β - pot (extH (N+1) g w) β = 0 by
    rw [increment,sub_add_cancel,sub_self],mul_zero,Real.exp_zero,one_mul] at hi
  exact hi

end BH

end
