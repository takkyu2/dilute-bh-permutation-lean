module

public import Gas.Labels

/-!
# Dropping only interactions incident to specified labels
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (e : Slots N k) {g t : ℝ}

theorem micro_drop (hg : 0 ≤ g) (ht : 0 ≤ t) (X Y : Config L N) :
    micro L N g t X Y ≤ micro L k 0 t (tags e X) (tags e Y) *
      micro L (N-k) g t (rest e X) (rest e Y) := by
  simp only [micro,of_apply,weight,zero_mul,zero_div,mul_zero,Real.exp_zero,one_mul]
  rw [mul_left_comm _ (Real.exp _), ← lift_split]
  apply mul_le_mul_of_nonneg_right _ (lift_walk_nonneg ht X Y)
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (rest_pairs e X) (rest_pairs e Y)) hg)
      (by norm_num)) ht

theorem iter_drop (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (X Y : Config L N) :
    (micro L N g t ^ n) X Y ≤ (micro L k 0 t ^ n) (tags e X) (tags e Y) *
      (micro L (N-k) g t ^ n) (rest e X) (rest e Y) := by
  induction n generalizing Y with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split
    next h => subst Y;simp
    split_ifs <;> norm_num
  | succ n ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [← sum_split e]
    apply sum_le_sum
    intro Z _
    refine (mul_le_mul (ih Z) (micro_drop e hg ht Z Y) ((micro_sub hg ht).pos _ _)
      (mul_nonneg (((micro_sub le_rfl ht).pow n).pos _ _)
        (((micro_sub hg ht).pow n).pos _ _))).trans_eq ?_
    ring

theorem paths_drop (hg : 0 ≤ g) (ht : 0 < t) (X Y : Config L N) :
    paths L N g t X Y ≤ liftAll k (walk L t) (tags e X) (tags e Y) *
      paths L (N-k) g t (rest e X) (rest e Y) := by
  rw [← paths_free ht]
  exact le_of_tendsto_of_tendsto (mesh_limit hg ht X Y) ((mesh_limit le_rfl ht _ _).mul
    (mesh_limit hg ht _ _)) (Eventually.of_forall fun n => iter_drop e hg (by positivity) n X Y)

end Dilute
