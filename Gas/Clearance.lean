module

public import Gas.TrialTail

/-!
# Extracting many disjoint neighborhoods from a bounded-degree relation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

def Apart (D : ι → Finset ι) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j)

theorem apart_subset (D : ι → Finset ι) (m : ℕ) (hd : ∀ i, (D i).card ≤ m)
    (hr : ∀ i ∈ S, i ∈ D i) (hs : ∀ i ∈ S, ∀ j ∈ D i, i ∈ D j) :
    ∃ T ⊆ S, Apart D T ∧ S.card ≤ T.card*m^2 := by
  let F := S.powerset.filter fun T => Apart D T
  obtain ⟨T,hT,hmax⟩ := exists_max_image F Finset.card (by
    exact ⟨∅,mem_filter.mpr ⟨by simp,by simp [Apart]⟩⟩)
  obtain ⟨ht,hp⟩ := mem_filter.mp hT
  rw [mem_powerset] at ht
  refine ⟨T,ht,hp,?_⟩
  have hc : S ⊆ T.biUnion (fun j => (D j).biUnion D) := by
    intro i hi
    by_contra hn
    have he (j) (hj : j ∈ T) : Disjoint (D i) (D j) :=
      disjoint_left.mpr fun k hk hh =>
        hn (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨k,hh,hs i hi k hk⟩⟩)
    have hu : i ∉ T := fun h => disjoint_left.mp (he i h) (hr i hi) (hr i hi)
    have hv : insert i T ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ht),?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hu' <;> rcases mem_insert.mp hy with rfl|hv'
      · exact (ne rfl).elim
      · exact he y hv'
      · exact (he _ hu').symm
      exact hp x hu' y hv' ne
    exact (Nat.lt_succ_self T.card).not_ge
      (by simpa only [card_insert_of_notMem hu] using hmax _ hv)
  apply (card_le_card hc).trans
  apply card_biUnion_le.trans
  apply le_trans _ (show (∑ _j ∈ T, m^2) ≤ _ by simp)
  refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
  apply (sum_le_sum fun i _ => hd i).trans
  simpa [sq] using Nat.mul_le_mul_right m (hd j)

end Marks

end Dilute
