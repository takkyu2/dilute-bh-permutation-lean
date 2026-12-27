module

public import Gas.CrossModes

/-!
# Real normalized free modes and permutation of the tag coordinates
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Spectrum (L k : ℕ) where
  U : Raw L k
  E : Config L k → ℝ
  orth : Uᵀ * U = 1
  diag : pathGen L k 0 = U * diagonal E * Uᵀ

theorem spectrum_exists (L k : ℕ) : Nonempty (Spectrum L k) := by
  obtain ⟨U,E,hu,he⟩ := split_real (pathGen_symm L k 0)
  exact ⟨⟨U,E,hu,he⟩⟩

namespace Spectrum

variable (s : Spectrum L k)

def phi (i X : Config L k) := Real.sqrt (volume L ^ k) * s.U X i

theorem phi_norm (i : Config L k) : meanSq (s.phi i) = 1 := by
  have h := congrFun (congrFun s.orth i) i
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  simp only [transpose_apply,← sq] at h
  have hh := pow_pos (volume_pos L) k
  simp only [meanSq,phi,mul_pow,Real.sq_sqrt hh.le,← mul_sum,h,mul_one,div_self hh.ne']

theorem phi_pair (i X Y : Config L k) :
    s.phi i X * s.phi i Y / volume L^k = s.U X i * s.U Y i := by
  have hh := pow_pos (volume_pos L) k
  rw [phi,phi,mul_mul_mul_comm,← sq,Real.sq_sqrt hh.le,mul_div_cancel_left₀ _ hh.ne']

theorem col_eigen (i : Config L k) :
    pathGen L k 0 *ᵥ s.U.col i = s.E i • s.U.col i := by
  have h : pathGen L k 0 * s.U = s.U * diagonal s.E := by
    rw [s.diag,Matrix.mul_assoc _ _ s.U,s.orth,Matrix.mul_one]
  funext X
  have hh := congrFun (congrFun h X) i
  rw [mul_diagonal,mul_comm] at hh
  exact hh

theorem phi_eigen (i : Config L k) :
    pathGen L k 0 *ᵥ s.phi i = s.E i • s.phi i := by
  change pathGen L k 0 *ᵥ (Real.sqrt (volume L ^ k) • s.U.col i) = _
  rw [mulVec_smul,s.col_eigen,smul_comm]
  rfl

theorem en_nn (i : Config L k) : 0 ≤ s.E i := by
  have h := sum_nonneg (s := univ) fun X _ =>
    sum_nonneg (s := univ) fun a _ => sq_nonneg (slope (s.U.col i) X a)
  have hu : s.U.col i ⬝ᵥ s.U.col i = 1 := by
    exact (congrFun (congrFun s.orth i) i).trans (Matrix.one_apply_eq _)
  rw [free_energy,s.col_eigen,dotProduct_smul,smul_eq_mul,hu,mul_one] at h
  linarith

def shiftBy (σ : Perm k) (i X : Config L k) := s.phi i (X ∘ σ)

theorem shift_eigen (σ : Perm k) (i : Config L k) :
    pathGen L k 0 *ᵥ s.shiftBy σ i = s.E i • s.shiftBy σ i := by
  funext X
  unfold shiftBy
  rw [← gen_perm,s.phi_eigen]
  rfl

theorem shift_norm (σ : Perm k) (i : Config L k) : meanSq (s.shiftBy σ i) = 1 := by
  rw [← s.phi_norm i,meanSq,meanSq]
  congr 1
  exact Equiv.sum_comp (rename σ) (fun X => s.phi i X ^ 2)

theorem half_cap {D β : ℝ} (hb : 0 < β) (hd : 1 ≤ D)
    (ht : side L^2/(4*D) ≤ β/2) :
    ∑ i, weight (s.E i) (β/2) ≤ ((6*D)^3)^k := by
  rw [← total_form s.orth s.diag,total,← paths,paths_free (half_pos hb)]
  exact heat_trace k hd ht

end Spectrum

end Dilute
