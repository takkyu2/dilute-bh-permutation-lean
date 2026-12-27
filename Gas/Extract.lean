module

public import Gas.FreeCycles

/-!
# Removing any prescribed submultiset and the mixed factorial moment identity
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {V W M : Shape} {p : Perm N → ℝ}

def selections (V M : Shape) := ∏ j ∈ V.toFinset, (M.count j).choose (V.count j)

theorem selections_extend {I : Finset ℕ} (h : V.toFinset ⊆ I) (M : Shape) :
    selections V M = ∏ j ∈ I, (M.count j).choose (V.count j) := by
  refine prod_subset h fun i _ hi => ?_
  simp [Multiset.count_eq_zero.mpr (show i ∉ V by simpa using hi)]

theorem selections_zero (h : ¬V ≤ M) : selections V M = 0 := by
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact prod_eq_zero (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt hj)))
    (Nat.choose_eq_zero_of_lt hj)

theorem selections_size (V W : Shape) :
    selections V (V+W) * stabilizerSize V * stabilizerSize W = stabilizerSize (V+W) := by
  let I := V.toFinset ∪ W.toFinset
  have hv : V.toFinset ⊆ I := subset_union_left
  have hw : W.toFinset ⊆ I := subset_union_right
  have h : selections V (V+W) * symfac V * symfac W = symfac (V+W) := by
    rw [selections_extend hv,symfac_extend hv,symfac_extend hw,
      symfac_extend (M := V+W) (I := I) (by simp [I]),← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Multiset.count_add,add_comm (V.count i),mul_right_comm _ (V.count i).factorial,
      Nat.add_choose_mul_factorial_mul_factorial]
  unfold stabilizerSize
  rw [Multiset.prod_add,← h]
  ring

theorem selections_weight (hv : positive V) (hw : positive W) :
    weight (V+W) * selections V (V+W) = weight V * weight W := by
  have ha := (Nat.cast_pos (α := ℝ)).mpr (size_positive hv)
  have hb := (Nat.cast_pos (α := ℝ)).mpr (size_positive hw)
  have hc := (Nat.cast_pos (α := ℝ)).mpr (size_positive (positive_add.mpr ⟨hv,hw⟩))
  unfold weight
  field_simp
  exact_mod_cast selections_size V W

theorem extract (hv : V ∈ classes k) (hk : k ≤ N) (f : Shape → ℝ) :
    E N (fun M => (selections V M:ℝ) * f M) =
      weight V * E (N-k) (fun W => f (V+W)) := by
  have he : (classes N).filter (fun M => V ≤ M) = (classes (N-k)).image (V+·) := by
    ext M
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hm,hu⟩
      obtain ⟨W,rfl⟩ := exists_add_of_le hu
      refine ⟨W,mem_classes.mpr ⟨(positive_add.mp (mem_classes.mp hm).1).2,?_⟩,rfl⟩
      have hs := (mem_classes.mp hm).2
      rw [Multiset.sum_add,(mem_classes.mp hv).2] at hs;omega
    rintro ⟨W,hw,rfl⟩
    exact ⟨by simpa [Nat.add_sub_of_le hk] using class_add hv hw,le_add_of_nonneg_right (by simp)⟩
  unfold E
  refine (sum_subset (filter_subset (fun M => V ≤ M) (classes N)) ?_).symm.trans ?_
  · intro M hm hn
    have hu : ¬ V ≤ M := fun e => hn (mem_filter.mpr ⟨hm,e⟩)
    simp [selections_zero hu]
  rw [he,sum_image (fun _ _ _ _ e => add_left_cancel e),mul_sum]
  exact sum_congr rfl fun W hw => by
    rw [← mul_assoc,selections_weight (mem_classes.mp hv).1 (mem_classes.mp hw).1,mul_assoc]

theorem Central.factorial (hp : Central p) (e : Slots N k) (σ : Perm k) (hk : k ≤ N) :
    E N (fun M => (selections (profile σ) M:ℝ) * density p M) =
      weight (profile σ) * named p e σ := by
  rw [extract (profile_mem σ) hk,hp.insert e σ]

end Dilute
