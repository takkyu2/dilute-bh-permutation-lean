module

public import Gas.Restrict
public import Gas.Drop
public import Gas.Equilibrium

/-!
# Internal measurement between symmetric cuts
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (e : Slots N k) {g β s : ℝ}

theorem paths_add (L N : ℕ) (g u v : ℝ) :
    paths L N g (u+v) = paths L N g u * paths L N g v := thermal_add (pathGen_symm _ _ _) _ _

theorem bare_add (L N : ℕ) (g u v : ℝ) :
    bare L N g (u+v) = bare L N g u * bare L N g v := thermal_add (ext_symm _ _ _) _ _

theorem left_action (L N : ℕ) (g t : ℝ) :
    (B L N)ᵀ * paths L N g t = bare L N g t * (B L N)ᵀ := by
  simpa only [transpose_mul,paths_symm,show (bare L N g t)ᵀ = bare L N g t
    from thermal_symm (ext_symm _ _ _) t] using congrArg Matrix.transpose
      (show paths L N g t * B L N = B L N * bare L N g t from paths_acts _ _ _ _)

theorem read_middle (F : Config L N → ℝ) (g β s : ℝ) :
    diagTrace (paths L N g β) F = (bare L N g (β-(s+s)) *
      stamped (paths L N g s * diagonal F * paths L N g s)).trace := by
  have h (t : ℝ) : paths L N g t * B L N = B L N * bare L N g t := paths_acts _ _ _ _
  simp only [diagTrace,closure,stamped,Matrix.mul_assoc,h]
  rw [← Matrix.mul_assoc (B L N)ᵀ (paths _ _ _ _),left_action]
  simp only [Matrix.mul_assoc]
  conv_rhs => rw [← Matrix.mul_assoc,← bare_add,trace_mul_comm]
  simp only [Matrix.mul_assoc,← bare_add,show s+(β-(s+s)+s)=β by ring]

theorem forget_entry (U : Raw L (N-k)) (X Y : Config L N) :
    ((forget L e)ᵀ * U * forget L e) X Y = U (rest e X) (rest e Y) / (volume L ^ k) := by
  simp only [Matrix.mul_apply,forget,transpose_apply,of_apply,ite_mul,mul_ite,zero_mul,
    mul_zero,sum_ite_eq,mem_univ,ite_true]
  have hv := volume_pos L
  rw [mul_comm _ (U _ _),mul_assoc,← sq, inv_pow, Real.sq_sqrt (by positivity),div_eq_mul_inv]

theorem stamped_forget (g t : ℝ) :
    stamped ((forget L e)ᵀ * paths L (N-k) g t * forget L e) =
      (lowerTags L e)ᵀ * (bare L (N-k) g t * lowerTags L e) := by
  let T := lowerTags L e
  have h : (B L N)ᵀ * (forget L e)ᵀ = Tᵀ * (B L (N-k))ᵀ := by
    rw [← transpose_mul,← transpose_mul,lowerTags_acts]
  rw [stamped,← Matrix.mul_assoc, ← Matrix.mul_assoc,h]
  simp only [Matrix.mul_assoc,← lowerTags_acts]
  rw [← Matrix.mul_assoc (paths _ _ _ _) (B _ _),show paths L (N-k) g t * B L (N-k) =
     B L (N-k) * bare L (N-k) g t from paths_acts _ _ _ _,
     Matrix.mul_assoc,← Matrix.mul_assoc (B _ _)ᵀ (B _ _),B_isometry, Matrix.one_mul]

end Dilute
