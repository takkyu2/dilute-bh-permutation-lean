module

public import Gas.ClassMean

/-!
# Descending order statistics and padded finite lists
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev Pieces := Multiset ℝ

def Valid (M : Pieces) := ∀ x ∈ M, 0 ≤ x

def ranked (M : Pieces) (i : ℕ) : ℝ := (M.sort (· ≥ ·)).getD i 0

variable {M U : Pieces} {x y : ℝ}

theorem Valid.cons (h : Valid M) (hx : 0 ≤ x) : Valid (x ::ₘ M) := by
  intro z hz
  rcases Multiset.mem_cons.mp hz with rfl|hz
  · exact hx
  exact h _ hz

theorem valid_zero : Valid 0 := by simp [Valid]

theorem ranked_sum (M : Pieces) : HasSum (ranked M) M.sum := by
  suffices h : ∀ l : List ℝ, HasSum (fun i => l.getD i 0) l.sum by
    unfold ranked
    simpa only [← Multiset.sum_coe,Multiset.sort_eq] using h (M.sort (· ≥ ·))
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,add_comm,← hasSum_nat_add_iff' 1]
    simpa using ih

theorem Valid.ranked_nn (h : Valid M) (i : ℕ) : 0 ≤ ranked M i := by
  have H : ∀ x ∈ M.sort (· ≥ ·), 0 ≤ x := by
    simpa only [Valid,← Multiset.mem_coe,Multiset.sort_eq] using h
  unfold ranked
  generalize M.sort (· ≥ ·) = l at H ⊢
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => exact H _ (by simp)
    | succ i => exact ih i (fun b hb => H b (by simp [hb]))

theorem ranked_gt (hx : 0 ≤ x) (M : Pieces) (i : ℕ) :
    x < ranked M i ↔ i < (M.filter (x < ·)).card := by
  suffices h : ∀ (l : List ℝ), l.Pairwise (· ≥ ·) →
      ∀ j : ℕ, x < l.getD j 0 ↔ j < ((l : Pieces).filter (x < ·)).card by
    simpa only [ranked,Multiset.sort_eq] using
      h (M.sort (· ≥ ·)) (Multiset.pairwise_sort M _) i
  intro l hl
  induction l with
  | nil => simp [not_lt.mpr hx]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    intro j
    rw [show ((a :: l : List ℝ) : Pieces) = a ::ₘ (l : Pieces) by rfl]
    by_cases hax : x < a
    · rw [Multiset.filter_cons_of_pos _ hax, Multiset.card_cons]
      cases j with
      | zero => simp [hax]
      | succ j => simpa using ih hl j
    have he : (l : Pieces).filter (x < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun b hb => not_lt.mpr ((ha b hb).trans (le_of_not_gt hax))
    rw [Multiset.filter_cons_of_neg _ hax,he]
    cases j with
    | zero => simp [hax]
    | succ j => simpa [he] using ih hl j

theorem ranked_order (hu : Valid U)
    (h : ∀ t : ℝ, 0 ≤ t → (M.filter (t < ·)).card ≤ (U.filter (t < ·)).card)
    (i : ℕ) : ranked M i ≤ ranked U i := by
  by_contra! he
  have hn := hu.ranked_nn i
  exact (lt_irrefl _) ((ranked_gt hn U i).mpr
    (lt_of_lt_of_le ((ranked_gt hn M i).mp he) (h _ hn)))

theorem ranked_mono (hu : Valid U) (hle : M ≤ U) (i : ℕ) :
    ranked M i ≤ ranked U i :=
  ranked_order hu (fun _ _ => Multiset.card_le_card (Multiset.filter_le_filter _ hle)) i

theorem Valid.replace (hm : Valid M) (hy : 0 ≤ y) (hxy : x ≤ y) (i : ℕ) :
    ranked (x ::ₘ M) i ≤ ranked (y ::ₘ M) i := by
  refine ranked_order (hm.cons hy) ?_ i
  intro t _
  by_cases h : t < x
  · simp [Multiset.filter_cons_of_pos _ h,Multiset.filter_cons_of_pos _ (h.trans_le hxy)]
  rw [Multiset.filter_cons_of_neg _ h]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))

theorem Valid.add_zero (hm : Valid M) : ranked (0 ::ₘ M) = ranked M := by
  funext i
  refine le_antisymm (ranked_order hm ?_ i)
    (ranked_mono (hm.cons le_rfl) (Multiset.le_cons_self _ _) i)
  intro t ht
  rw [Multiset.filter_cons_of_neg _ (not_lt.mpr ht)]

end Dilute
