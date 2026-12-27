module

public import Gas.Form
public import Gas.Energy

/-!
# Integrated contact costs in the symmetric equilibrium
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {n : ℕ} {g β t : ℝ}

def closure (R : Raw L N) := (stamped R).trace

def diagTrace (R : Raw L N) (F : Config L N → ℝ) :=
  closure (diagonal F * R)

theorem trace_halfCols (F : Config L N → ℝ) (g β : ℝ) :
    diagTrace (paths L N g β) F =
      ∑ m : Fock L N, ∑ X, F X * halfCol g β 0 m X ^ 2 := by
  let M := bare L N g (β/2)
  have hs : Mᵀ = M := thermal_symm (ext_symm _ _ _) _
  have he : M * M = bare L N g β := by
    unfold M bare
    rw [← thermal_add (ext_symm _ _ _),add_halves]
  have hh (m : Fock L N) : (B L N * M).col m = halfCol g β (0 : Landscape L) m := rfl
  calc
    _ = ((B L N * M)ᵀ * (diagonal F * (B L N * M))).trace := by
      have ha := paths_acts L N g β
      unfold Acts at ha
      rw [diagTrace, closure,stamped, Matrix.mul_assoc, Matrix.mul_assoc (diagonal F),ha,
        transpose_mul, hs, Matrix.mul_assoc M, trace_mul_comm M]
      simp only [Matrix.mul_assoc,he]
    _ = _ := by
      simp only [Matrix.trace,diag_apply]
      refine sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun X _ => by
        rw [transpose_apply,diagonal_mul]
        change (B L N * M).col m X * (F X * (B L N * M).col m X) = _
        rw [hh];ring

theorem free_acts (L N : ℕ) : Acts (tier N (lap L)) (freeK L N) := by
  have h : Acts (pathGen L N 0) (freeK L N) := external_acts N 0 _
  simpa only [pathGen_tier,zero_mul,diagonal_zero,zero_add] using h

theorem free_average (L N : ℕ) (g β : ℝ) :
    (∑ m : Fock L N, halfCol g β 0 m ⬝ᵥ tier N (lap L) *ᵥ halfCol g β 0 m) =
      sectorZ L N g β * meanK N g β (0 : Landscape L) := by
  rw [(free_acts L N).half g β 0,meanK,Gibbs,Matrix.smul_mul,trace_smul,
    smul_eq_mul,sectorZ,mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) _).ne']

def budget (L N : ℕ) (g : ℝ) : ℝ := N * (1 + 3/4 * (N:ℝ) / side L * (A L N g + 1.006))

theorem Half.avg (a : Half L n t) (N : ℕ) (hg : 0 ≤ g) (hβ : side L ^ 2 ≤ β) :
    diagTrace (paths L N g β) (diagonalFee n t) ≤ sectorZ L N g β * budget L N g := by
  rw [trace_halfCols]
  have h := sum_le_sum (s := univ) fun m : Fock L N =>
    fun _ => a.form (halfCol g β 0 m)
  apply h.trans
  simp only [sum_add_distrib,← mul_sum,halfCol_mass,free_average, sectorZ]
  have hz : 0 < sectorZ L N g β := total_pos (ext_symm _ _ _) _
  have hs := side_pos L
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (kinetic_cap N hg hβ) hz.le) _)
      (by positivity)) _).trans_eq ?_
  rw [budget,damp]
  simp only [sectorZ]
  field_simp
  ring

end Dilute
