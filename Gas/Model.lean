module

public import Mathlib

/-!
# Named canonical permutations on a simple cubic torus

The side is L+3. Hopping is one, and the constant 6N is included in H.
The trace uses all ordered configurations, including coincident entries.
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Dilute

abbrev Site (L : ℕ) := Fin 3 → ZMod (L+3)
abbrev Config (L N : ℕ) := Fin N → Site L
abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)
abbrev side (L : ℕ) : ℝ := (L : ℝ) + 3

variable {L N : ℕ}

def contact (X : Config L N) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else if X i = X j then 1 else 0) / 2

def bonds (x y : Site L) : ℝ := ∑ a : Fin 3,
  ((if x + Pi.single a 1 = y then 1 else 0) + (if x - Pi.single a 1 = y then 1 else 0) : ℝ)

def H (L N : ℕ) (g : ℝ) : Matrix (Config L N) (Config L N) ℝ :=
  diagonal (fun X => g * contact X + 6*N) - Matrix.of fun X Y =>
    ∑ i, if Function.update X i (Y i) = Y then bonds (X i) (Y i) else 0

def mass (L : ℕ) (g β : ℝ) (π : Perm N) : ℝ :=
  ∑ X, NormedSpace.exp ((-β) • H L N g) X (X ∘ π)

def totalMass (L N : ℕ) (g β : ℝ) := ∑ π : Perm N, mass L g β π

def law (L N : ℕ) (g β : ℝ) (π : Perm N) : ℝ :=
  mass L g β π / totalMass L N g β

def tv (p q : Perm N → ℝ) : ℝ := (∑ π, |p π - q π|) / 2

def pairProb (L : ℕ) (g β : ℝ) (i j : Fin N) : ℝ :=
  ∑ π : Perm N, if π.SameCycle i j then law L N g β π else 0

def swapCost (L N : ℕ) (g : ℝ) : ℝ :=
  let A := g * N / side L
  0.02 + 3 * (2.1*g + 1.5*A*(1+A))

end Dilute
