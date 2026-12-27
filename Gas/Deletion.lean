module

public import Gas.FirstHit
public import Gas.ClassMean

/-!
# Deleting untagged names, including cycles disjoint from all tags
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {α γ : Type}

/-- Read from a tag to the next tag along the original permutation. -/
def Induces (e : γ ↪ α) (π : Equiv.Perm α) (σ : Equiv.Perm γ) :=
  ∀ i, Arc π (Set.range e) (e i) (e (σ i))

def deletedLaw (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (σ : Perm k) :=
  ∑ π : Perm N, if Induces e π σ then p π else 0

theorem unique_induced [Finite α] [Finite γ] (e : γ ↪ α) (π : Equiv.Perm α) :
    ∃! σ, Induces e π σ := by
  have ha (i : γ) : ∃ j, Arc π (Set.range e) (e i) (e j) := by
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := arc_exists π (Set.mem_range_self (f := e) i)
    exact ⟨j,hj⟩
  choose t ht using ha
  have hi : Function.Injective t := by
    intro i j h
    apply e.injective
    have h' := ht i
    rw [h] at h'
    exact h'.source (ht j) (Set.mem_range_self _) (Set.mem_range_self _)
  refine ⟨Equiv.ofBijective t hi.bijective_of_finite,ht,?_⟩
  intro σ h
  exact Equiv.ext fun i => e.injective
    ((h i).target (ht i) (Set.mem_range_self _) (Set.mem_range_self _))

variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k} {p : Perm N → ℝ}

theorem Induces.flip (h : Induces e π σ) (i j : Fin k) :
    Induces e (π * Equiv.swap (e i) (e j)) (σ * Equiv.swap i j) := by
  intro l
  apply Arc.rewire
  · have he : Equiv.swap (e i) (e j) (e l) = e (Equiv.swap i j l) := by
      simp only [Equiv.swap_apply_def,e.injective.eq_iff,apply_ite e]
    rw [he]
    exact h _
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun a => hx ⟨i,a.symm⟩) (fun a => hx ⟨j,a.symm⟩)

theorem induces_flip (e : Fin k ↪ Fin N) (π : Perm N) (σ : Perm k) (i j : Fin k) :
    Induces e (π * Equiv.swap (e i) (e j)) (σ * Equiv.swap i j) ↔ Induces e π σ := by
  refine ⟨fun h => ?_,fun h => h.flip i j⟩
  simpa [mul_assoc] using h.flip i j

theorem deletedLaw_nn (hp : ∀ π, 0 ≤ p π) (e : Fin k ↪ Fin N) (σ : Perm k) :
    0 ≤ deletedLaw p e σ := sum_nonneg fun _ _ => ite_nonneg (hp _) le_rfl

theorem deletedLaw_sum (p : Perm N → ℝ) (e : Fin k ↪ Fin N) : ∑ σ, deletedLaw p e σ = ∑ π, p π := by
  unfold deletedLaw
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  obtain ⟨σ,h,hu⟩ := unique_induced e π
  rw [sum_eq_single_of_mem σ (mem_univ _) (fun τ _ ht => ite_eq_right (mt (hu τ) ht)),
    ite_eq_left h]

theorem deletedLaw_swap (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (σ : Perm k) (i j : Fin k) :
    |deletedLaw p e (σ * Equiv.swap i j) - deletedLaw p e σ| ≤
      ∑ π, |p (π * Equiv.swap (e i) (e j)) - p π| := by
  unfold deletedLaw
  conv_lhs => arg 1;lhs;rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (e i) (e j)))]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  simp only [Equiv.coe_mulRight,induces_flip]
  split <;> simp [abs_nonneg]

end Dilute
