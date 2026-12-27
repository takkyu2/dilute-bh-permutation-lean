module

public import Gas.Model

/-!
# Cutting and joining labelled cycles
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

open Equiv.Perm

/-- A cut of a permutation has equal flux in both directions. -/
theorem joins {π : Perm N} {i j : Fin N} (h : ¬π.SameCycle i j) :
    (π * Equiv.swap i j).SameCycle i j := by
  let τ := π * Equiv.swap i j
  let t : Fin N → ℝ := fun k => if τ.SameCycle i k then 1 else 0
  let f : Fin N → ℝ := fun k => if π.SameCycle i k then t k else 0
  have ht (k) : t (τ k) = t k := by simp [t]
  by_contra hx
  have hd (k : Fin N) : f k - f (π k) = if i = k then 1 else 0 := by
    simp only [f, sameCycle_apply_right]
    by_cases hi : i = k
    · subst k
      have he : τ j = π i := by simp [τ]
      have hh : ¬ τ.SameCycle i j := hx
      rw [← he, ht]
      simp [t, hh, SameCycle.rfl]
    rw [ite_eq_right hi]
    by_cases hj : j = k
    · simp [← hj,h]
    have he : τ k = π k := by simp [τ,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
    rw [← he,ht,sub_self]
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => hd k)
  simp [sum_sub_distrib, Equiv.sum_comp π f] at hh

/-- The overlap with a right translate controls the same-cycle probability. -/
theorem overlap_le (p : Perm N → ℝ) (hp : ∀ π, 0 ≤ p π) (i j : Fin N) :
    (∑ π, min (p π) (p (π * Equiv.swap i j))) ≤
      2 * ∑ π : Perm N, if π.SameCycle i j then p π else 0 := by
  let f (π : Perm N) := if π.SameCycle i j then p π else 0
  let s := Equiv.swap i j
  have h (π : Perm N) : min (p π) (p (π * s)) ≤ f π + f (π * s) := by
    by_cases he : π.SameCycle i j
    · apply (min_le_left _ _).trans
      simp only [f,ite_true,he,le_add_iff_nonneg_right]
      split
      · exact hp _
      exact le_rfl
    exact (min_le_right _ _).trans_eq (by simp [f,s,he,joins he])
  apply (sum_le_sum (s := univ) fun π _ => h π).trans_eq
  rw [sum_add_distrib, two_mul]
  exact congrArg ((∑ π, f π) + ·) (Equiv.sum_comp (Equiv.mulRight s) f)

end Dilute
