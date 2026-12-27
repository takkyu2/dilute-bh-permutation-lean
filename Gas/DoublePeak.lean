module

public import Gas.DoubleRoute
public import Gas.Peak

/-!
# The second-face destination statistic is unchanged by inserting the extra layer
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type}
variable {σ τ : Equiv.Perm α} {i j : α}
open Sum

variable [Fintype α] {R : Finset (α ⊕ α)} {S : Finset α}

def nextA (σ : Equiv.Perm α) : Option α → Option (α ⊕ α)
  | none => none
  | some i => some (inl (σ.symm i))

omit [Fintype α] in
theorem nextA_inj (σ : Equiv.Perm α) : Function.Injective (nextA σ) := by
  rintro (_|i) (_|j) <;> simp [nextA]

theorem Face.dest_eq (a : Face σ S R) (τ : Equiv.Perm α) (i : α) :
    dest (double σ τ) R (inr i) = nextA σ (dest (σ*τ) S i) := by
  cases he : dest (σ*τ) S i with
  | none =>
    rw [nextA,hit_none]
    rintro ⟨j|j,hj⟩
    · exact hit_none.mp he ⟨_,a.hit.mp hj⟩
    exact hj.1 (a.right j)
  | some z =>
    rw [nextA,dest_iff,a.hit,Equiv.apply_symm_apply]
    exact dest_iff.mp he

theorem Face.distinct (a : Face σ S R) (τ : Equiv.Perm α) (e : γ ↪ α) :
    Distinct (atB e) (double σ τ) R ↔ Distinct e (σ*τ) S := by
  have hn (z) : nextA σ z = none ↔ z = none := (nextA_inj σ).eq_iff (b:=none)
  simp only [Distinct,atB_apply,a.dest_eq,ne_eq,hn,Function.Injective,(nextA_inj σ).eq_iff]

theorem Face.peak_bound (a : Face σ S R) (τ : Equiv.Perm α) (U : Finset α)
    (I : Finset (α ⊕ α)) (hu : ∀ i ∈ U, inr i ∈ I) :
    peak (dest (σ*τ) S) U ≤ peak (dest (double σ τ) R) I := by
  apply peak_le
  intro z
  apply le_trans _ (to_peak _ _ (nextA σ z))
  let e : α ↪ α ⊕ α := ⟨inr,fun _ _ => Sum.inr.inj⟩
  have hs : U.map e ⊆ I := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hu j hj
  unfold count
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => flag_nn _))
  rw [sum_map]
  exact le_of_eq (sum_congr rfl fun i _ => by
    change flag _ = flag (dest _ _ (inr i) = _)
    rw [a.dest_eq,(nextA_inj σ).eq_iff])

end Dilute.Route
