module

public import Gas.Restrict
public import Gas.Removal

/-!
# A compressed Gibbs trace with an activity shift
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (e : Slots N k) {g β D r : ℝ}

theorem trace_short {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {A : SqR ι}
    (ha : Aᵀ = A) (β : ℝ) {T : Matrix κ ι ℝ} (ht : short T) :
    (thermal A β * (Tᵀ*T)).trace ≤ total A β := by
  simpa [total] using thermal_short ha β ht 1

theorem thermal_shift {ι : Type} [Fintype ι] [DecidableEq ι] (A : SqR ι) (r d : ℝ) :
    thermal (A + d • 1) r = Real.exp (-(r*d)) • thermal A r := by
  rw [thermal,thermal,smul_add,smul_smul,neg_mul,scalar_shift]

theorem Regime.compress (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    (hr : 0 ≤ r) (hb : 2*r ≤ β) {T : Matrix (Fock L (N-k)) (Fock L N) ℝ} (ht : short T) :
    (bare L N g (β-r) * (Tᵀ * (bare L (N-k) g r * T))).trace ≤
      (2 * Real.exp (r * (k*(D^38/side L^2)))) * sectorZ L N g β := by
  let d := k*(D^38/side L^2)
  let U := extH (N-k) g (0 : Landscape L)
  have hu : (U + d • 1)ᵀ = U + d • 1 := by
    rw [transpose_add,transpose_smul,transpose_one,show Uᵀ = U from ext_symm _ _ _]
  have h := slab_interpolate (ext_symm N g (0 : Landscape L)) hu hr hb T T
  have h' := trace_short hu β (short_transpose ht)
  rw [transpose_transpose] at h'
  have he := h.trans (add_le_add
    (add_le_add (trace_short (ext_symm _ _ _) _ ht) (trace_short (ext_symm _ _ _) _ ht)) h')
  rw [total, total,thermal_shift,thermal_shift,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at he
  change 2 * (Real.exp (-(r*d)) * _) ≤ sectorZ L N g β + sectorZ L N g β +
      Real.exp (-(β*d)) * sectorZ L (N-k) g β at he
  have hq := he.trans (add_le_add_right (a.remove hl k) _)
  rw [Real.exp_neg,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)] at hq
  unfold bare
  unfold U d at hq
  linarith only [hq,mul_pos (sector_pos L N g β) (Real.exp_pos (r * (k*(D^38/side L^2))))]

end Dilute
