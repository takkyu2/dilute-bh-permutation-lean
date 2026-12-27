module

public import Gas.RegularCycles

/-!
# The normalized symmetric sector and the finite-volume ideal reference
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {N : ℕ}

/-- Orthonormal orbit sums on all multisets of N sites, with repetitions. -/
def symBasis (L N : ℕ) : Matrix (Config L N) (Sym (Site L) N) ℝ :=
  Matrix.of fun X m =>
    if Sym.ofVector (List.Vector.ofFn X) = m then
      (Real.sqrt (Nat.card {Y : Config L N // Sym.ofVector (List.Vector.ofFn Y) = m}))⁻¹
    else 0

theorem trace_identity (L N : ℕ) (g β : ℝ) :
    (symBasis L N)ᵀ * symBasis L N = 1 ∧
    totalMass L N g β = (N.factorial:ℝ) *
      (NormedSpace.exp ((-β) • ((symBasis L N)ᵀ * H L N g * symBasis L N))).trace := by
  have he : symBasis L N = BH.B L N := by
    ext X m
    simp only [symBasis,BH.B,of_apply,BH.copies,BH.pack,Nat.card_eq_fintype_card]
    rfl
  rw [he]
  refine ⟨B_isometry L N,?_⟩
  rw [norm_eq,order_eq,H_eq]
  change _ = (N.factorial:ℝ) * (NormedSpace.exp ((-β) • stamped (pathGen L N g))).trace
  rw [pathGen,(external_acts N g (0 : Landscape L)).stamp]
  rfl

theorem ideal_identity (L : ℕ) {β : ℝ} (hβ : 0 < β) (π : Perm N) :
    mass L 0 β π = ((profile π).map fun j : ℕ =>
      ∑ p : Site L, Real.exp (-(j*β) * ∑ a, (2 - 2*(ZMod.stdAddChar (p a)).re))).prod := free_factor L hβ π

end Dilute
