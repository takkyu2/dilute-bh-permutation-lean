module

public import Gas.ShareVariance

/-!
# Matching empirical and physical masses before sorting the cycles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}
variable {V : Type} [Fintype V] [DecidableEq V] {x : Fin k → V}

def entries (f : V → ℝ) : Pieces := univ.val.map f

omit [DecidableEq V] in
theorem entries_valid {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) : Valid (entries f) := by
  intro y hy
  obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hy
  exact hf v

omit [DecidableEq V] in
theorem entries_mono {f g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (h : ∀ v, f v ≤ g v) (i : ℕ) :
    ranked (entries f) i ≤ ranked (entries g) i := by
  apply ranked_order (entries_valid hg) _ i
  intro t _
  simp only [entries,Multiset.filter_map,Multiset.card_map,← filter_val]
  exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 (h v)⟩

omit [DecidableEq V] in
theorem ordered_cost {f g : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) :
    dist (sortMass (entries f)) (sortMass (entries g)) ≤ ∑ v, |f v - g v| := by
  let h := fun v => min (f v) (g v)
  apply (dist_triangle _ (sortMass (entries h)) _).trans
  rw [dist_comm (sortMass (entries h)),dist_ranked_of_le (entries_mono hf (fun v => min_le_left _ _)),
    dist_ranked_of_le (entries_mono hg (fun v => min_le_right _ _))]
  simp only [entries,sum_map_val,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rcases le_total (f v) (g v) with hv|hv
  · rw [min_eq_left hv,sub_self,zero_add,abs_of_nonpos (sub_nonpos.mpr hv),neg_sub]
  rw [min_eq_right hv,sub_self,add_zero,abs_of_nonneg (sub_nonneg.mpr hv)]

theorem Coding.sorted (a : Coding σ x) :
    sortMass (entries (share x)) = fractions k (profile σ) := by
  rw [← a.hist,fractions]
  have he (t : ℝ) (ht : 0 ≤ t) :
      ((entries (share x)).filter (t < ·)).card =
        ((lengths (k:ℝ)⁻¹ (histogram x)).filter (t < ·)).card := by
    simp only [entries,lengths,histogram,Multiset.map_map,Multiset.filter_map,Multiset.card_map,
      ← filter_val,filter_filter]
    apply congrArg Multiset.card
    apply congrArg Finset.val
    ext v
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply,share]
    refine ⟨fun hv => ⟨?_,hv⟩,And.right⟩
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at hv
    exact ht.not_gt hv
  ext i
  rw [sortMass_apply,sortMass_apply]
  exact le_antisymm (ranked_order (valid_lengths (by positivity) _) (fun t ht => (he t ht).le) i)
    (ranked_order (entries_valid (share_nn x)) (fun t ht => (he t ht).ge) i)

theorem sorted_distance (e : Fin k ↪ Fin N) (π : Perm N) :
    dist (fractions N (profile π)) (fractions k (profile (restrictTo e π))) ≤
      ∑ v, |share (orbit π ∘ e) v - share (orbit π) v| := by
  rw [dist_comm,← (words π).sorted,← (sample_words e π).sorted]
  exact ordered_cost (share_nn _) (share_nn _)

end Sample

end Dilute
