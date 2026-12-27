module

public import Gas.SizeBias

/-!
# Charging every coarsening to the partition obtained by a single group collapse
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {M U V : Shape} {G : Shape → ℝ} {j : ℕ}

def bank (N : ℕ) (G : Shape → ℝ) (M : Shape) :=
  ∑ j ∈ Icc 1 N, ∑ U ∈ classes (N-j), if U ≤ M then G (j ::ₘ U) else 0

theorem bank_nn (h : ∀ M, 0 ≤ G M) (N : ℕ) (M : Shape) : 0 ≤ bank N G M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact h _; exact le_rfl

theorem bank_get (h : ∀ M, 0 ≤ G M) (he : j ::ₘ U ∈ classes N) (hu : U ≤ M) :
    G (j ::ₘ U) ≤ bank N G M := by
  have hi := Multiset.mem_cons_self j U
  have hj : j ∈ Icc 1 N := mem_Icc.mpr ⟨(mem_classes.mp he).1 _ hi,class_le he hi⟩
  have ht := class_erase he hi
  rw [Multiset.erase_cons_head] at ht
  refine le_trans ?_ (single_le_sum (s := Icc 1 N) (f := fun k =>
    ∑ V ∈ classes (N-k), if V ≤ M then G (k ::ₘ V) else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split;exact h _;exact le_rfl) hj)
  exact (le_of_eq (ite_eq_left hu).symm).trans
    (single_le_sum (s := classes (N-j)) (f := fun V => if V ≤ M then G (j ::ₘ V) else 0)
      (fun _ _ => by split;exact h _;exact le_rfl) ht)

theorem sum_ancestors (h : U ∈ classes (N-j)) (hj : j ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    E N (fun M => if U ≤ M then c else 0) ≤ weight U * c := by
  have ht : (classes N).filter (fun M => U ≤ M) = (classes j).image (U+·) := by
    ext M
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hm,hu⟩
      obtain ⟨V,rfl⟩ := exists_add_of_le hu
      refine ⟨V,mem_classes.mpr ⟨(positive_add.mp (mem_classes.mp hm).1).2,?_⟩,rfl⟩
      have hs := (mem_classes.mp hm).2
      rw [Multiset.sum_add,(mem_classes.mp h).2] at hs;omega
    rintro ⟨V,hv,rfl⟩
    exact ⟨by simpa [Nat.sub_add_cancel hj] using class_add h hv,le_add_of_nonneg_right (by simp)⟩
  unfold E
  simp only [mul_ite,mul_zero,← sum_filter,ht,sum_image (fun _ _ _ _ e => add_left_cancel e)]
  refine (sum_le_sum fun V _ => mul_le_mul_of_nonneg_right
    (weight_add (mem_classes.mp h).1 V) hc).trans_eq ?_
  rw [← sum_mul,← mul_sum,weight_sum,mul_one]

theorem bank_sum (h : ∀ M, 0 ≤ G M) (N : ℕ) : E N (bank N G) ≤ N * E N G := by
  unfold bank
  simp only [E_sum]
  rw [← first_length]
  exact sum_le_sum fun j hj => sum_le_sum fun U hu =>
    sum_ancestors hu (mem_Icc.mp hj).2 (h _)

end Dilute
