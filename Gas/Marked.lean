module

public import Gas.Census

/-!
# Exact size-biased cycle removal under the uniform class weights
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {M U : Shape} {i j : ℕ}

def multiplicity (j : ℕ) (M : Shape) : ℝ := M.count j

def marked (j : ℕ) (M : Shape) := j * multiplicity j M

theorem multiplicity_nn (j : ℕ) (M : Shape) : 0 ≤ multiplicity j M := Nat.cast_nonneg _
theorem marked_nn (j : ℕ) (M : Shape) : 0 ≤ marked j M :=
  mul_nonneg (Nat.cast_nonneg _) (multiplicity_nn _ _)

theorem marked_zero (h : j ∉ M) : marked j M = 0 := by
  simp [marked,multiplicity,Multiset.count_eq_zero.mpr h]

theorem marked_cons (M : Shape) (j : ℕ) :
    marked j (j ::ₘ M) = j * ((M.count j:ℝ)+1) := by
  simp [marked,multiplicity]

theorem marked_insert (hj : 0 < j) (hN : j ≤ N) (f : Shape → ℝ) :
    E N (fun M => marked j M * f M) = E (N-j) (fun M => f (j ::ₘ M)) := by
  have h : (classes N).filter (fun M => j ∈ M) =
      (classes (N-j)).image (fun M => j ::ₘ M) := by
    ext M
    rw [mem_filter,mem_image]
    refine ⟨fun ⟨hm,hj'⟩ => ⟨_,class_erase hm hj',Multiset.cons_erase hj'⟩,?_⟩
    rintro ⟨U,hu,rfl⟩
    exact ⟨by simpa [Nat.add_sub_of_le hN] using class_cons hj hu,Multiset.mem_cons_self _ _⟩
  unfold E
  refine (sum_subset (filter_subset (fun M => j ∈ M) (classes N)) ?_).symm.trans ?_
  · intro M hm hn
    have hh : j ∉ M := fun he => hn (mem_filter.mpr ⟨hm,he⟩)
    simp [marked_zero hh]
  rw [h,sum_image]
  · refine sum_congr rfl fun U _ => ?_
    rw [← mul_assoc,marked_cons,weight_cons _ hj]
  exact fun U _ V _ h => by simpa only [Multiset.erase_cons_head] using congrArg (fun W : Shape => W.erase j) h

theorem marked_erase (hj : 0 < j) (hN : j ≤ N) (f : Shape → ℝ) :
    E N (fun M => marked j M * f (M.erase j)) = E (N-j) f := by
  simpa only [Multiset.erase_cons_head] using
    marked_insert hj hN (fun M => f (M.erase j))

theorem marked_amount (h : M ∈ classes N) (n : ℕ) (hn : N ≤ n) :
    (∑ j ∈ Icc 1 n, marked j M) = N := by
  obtain ⟨π,rfl⟩ := representative h
  have hs (i : Fin N) : (∑ j ∈ Icc 1 n, indicator j (len π i)) = 1 := by
    have hi : len π i ≤ n := (by simpa [len] using card_le_univ (orbit π i) :
      len π i ≤ N).trans hn
    simp [indicator,mem_Icc.mpr ⟨len_pos π i,hi⟩]
  have he (j) : marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  simp only [he]
  rw [sum_comm];simp [hs]

theorem marked_le (h : M ∈ classes N) (j : ℕ) : marked j M ≤ N := by
  by_cases hj : j ∈ M
  · rw [← marked_amount h N le_rfl]
    exact single_le_sum (s := Icc 1 N) (f := fun i => marked i M) (fun _ _ => marked_nn _ _)
      (mem_Icc.mpr ⟨(mem_classes.mp h).1 _ hj,class_le h hj⟩)
  rw [marked_zero hj];positivity

end Dilute
