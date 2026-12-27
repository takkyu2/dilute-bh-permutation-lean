module

public import BH.ChoicesOfPaths

/-!
# Products with their first two degrees removed
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {ι : Type} [DecidableEq ι] {Ω : Type} [Fintype Ω]

def above (I : Finset ι) (d : ι → ℝ) := (∏ i ∈ I, (1+d i)) - 1
def second (I : Finset ι) (d : ι → ℝ) := above I d - ∑ i ∈ I, d i

theorem above_insert {I : Finset ι} {i : ι} (hi : i ∉ I) (d : ι → ℝ) :
    above (insert i I) d = above I d + d i * (1 + above I d) := by
  rw [above,above,prod_insert hi];ring

theorem second_insert {I : Finset ι} {i : ι} (hi : i ∉ I) (d : ι → ℝ) :
    second (insert i I) d = second I d + d i * above I d := by
  rw [second,second,above_insert hi,sum_insert hi];ring

theorem abs_remainder (I : Finset ι) (d : ι → ℝ) :
    |above I d| ≤ above I (fun i => |d i|) ∧
    |second I d| ≤ second I (fun i => |d i|) := by
  induction I using Finset.induction_on with
  | empty => simp [second,above]
  | @insert i I hi ih =>
    rw [above_insert hi,above_insert hi,second_insert hi,second_insert hi]
    constructor
    · refine (abs_add_le _ _).trans (add_le_add ih.1 ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_one];exact add_le_add_right ih.1 _
    refine (abs_add_le _ _).trans (add_le_add ih.2 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ih.1 (abs_nonneg _)

theorem prod_top (p : Law Ω) (f : Ω → ι → ℝ) (I J : Finset ι) (hd : Disjoint I J)
    {C b : ℝ} (h : ∀ K ⊆ I ∪ J, (p.avg fun w => ∏ j ∈ K, f w j) ≤ C * b^K.card) :
    (p.avg fun w => above I (f w) * ∏ j ∈ J, f w j) ≤
      C * ((1+b)^I.card-1) * b^J.card := by
  have eq (w : Ω) : above I (f w) * (∏ j ∈ J, f w j) + ∏ j ∈ J, f w j =
      ∑ K ∈ I.powerset, ∏ j ∈ K ∪ J, f w j := by
    have hu (K) (hk : K ∈ I.powerset) : (∏ j ∈ K ∪ J, f w j) =
        (∏ j ∈ K, f w j) * ∏ j ∈ J, f w j := prod_union (hd.mono_left (mem_powerset.mp hk))
    rw [sum_congr rfl hu,← sum_mul,← prod_one_add,above]
    ring
  have hz (w : Ω) : above I (f w) * (∏ j ∈ J, f w j) =
      ∑ K ∈ I.powerset.erase ∅, ∏ j ∈ K ∪ J, f w j := by
    have hh := eq w
    rw [← sum_erase_add _ _ (show (∅ : Finset ι) ∈ I.powerset by simp),empty_union] at hh
    exact add_right_cancel hh
  simp_rw [hz]
  rw [Law.sum]
  refine (sum_le_sum (fun K hK => h (K ∪ J)
    (union_subset_union (mem_powerset.mp (mem_of_mem_erase hK)) (Subset.refl _)))).trans_eq ?_
  have hu (K) (hk : K ∈ I.powerset.erase (∅ : Finset ι)) :
      C * b^(K ∪ J).card = C * (∏ _ ∈ K, b) * b^J.card := by
    rw [card_union_of_disjoint (hd.mono_left (mem_powerset.mp (mem_of_mem_erase hk))),
      pow_add,prod_const,mul_assoc]
  rw [sum_congr rfl hu,← sum_mul,← mul_sum, sum_erase_eq_sub
    (show (∅ : Finset ι) ∈ I.powerset by simp),prod_empty,← prod_one_add,prod_const]

theorem exp_low (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hn : n*b ≤ 1/2) :
    (1+b)^n - 1 ≤ 2*n*b := by
  have he : (1+b)^n ≤ Real.exp (n*b) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp b]) n
  have ht : 1 - n*b ≤ Real.exp (-(n*b)) := by linarith [Real.add_one_le_exp (-(n*b))]
  rw [Real.exp_neg, ← one_div,le_div_iff₀ (Real.exp_pos _)] at ht
  have h : (1 - n*b) * ((1+b)^n - 1) ≤ n*b := by
    linarith only [ht,mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - n*b)]
  nlinarith [one_le_pow₀ (show 1 ≤ 1+b by linarith) (n := n)]

theorem prod_second (p : Law Ω) (f : Ω → ι → ℝ) (I : Finset ι)
    {C b : ℝ} (h : ∀ K ⊆ I, (p.avg fun w => ∏ j ∈ K, f w j) ≤ C * b^K.card)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (hn : I.card * b ≤ 1/2) :
    (p.avg fun w => second I (f w)) ≤ C * (I.card * b)^2 := by
  induction I using Finset.induction_on with
  | empty => simp [second,above,Law.const]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_succ] at hn ⊢
    have hi' : I.card*b ≤ 1/2 := by linarith
    have h1 := ih (fun _ hk => h _ (hk.trans (subset_insert i I))) hi'
    have h2 := prod_top p f I {i} (by simpa using hi)
      (C := C) (b := b) (by simpa [union_comm] using h)
    simp only [prod_singleton,card_singleton,pow_one] at h2
    simp only [second_insert hi,Law.add,mul_comm (f _ i)]
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_low I.card hb hi') hc) hb
    linarith only [h1,h2,ht,mul_nonneg hc (sq_nonneg b)]

end Dilute
