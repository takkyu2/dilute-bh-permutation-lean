module

public import Gas.Class

/-!
# Conjugacy classes including one-cycles and multisets of positive parts
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev Shape := Multiset ℕ

def positive (M : Shape) := ∀ j ∈ M, 0 < j

def profile (π : Perm N) : Shape := π.partition.parts

def classes (N : ℕ) := univ.image (@profile N)

variable {M U : Shape} {i j : ℕ}

theorem profile_mem (π : Perm N) : profile π ∈ classes N := mem_image_of_mem _ (mem_univ _)

theorem representative (h : M ∈ classes N) : ∃ π : Perm N, profile π = M := by
  simpa only [classes,mem_image,mem_univ,true_and] using h

theorem profile_conj {π σ : Perm N} : IsConj π σ ↔ profile π = profile σ := by
  rw [Equiv.Perm.partition_eq_of_isConj,Nat.Partition.ext_iff];rfl

theorem profile_sum (π : Perm N) : (profile π).sum = N := by
  rw [profile,π.partition.parts_sum,Fintype.card_fin]

theorem profile_pos (π : Perm N) : positive (profile π) :=
  fun _ h => π.partition.parts_pos h

theorem profile_eq (π : Perm N) :
    profile π = π.cycleType + Multiset.replicate (N - π.cycleType.sum) 1 := by
  rw [profile,Equiv.Perm.parts_partition,Fintype.card_fin,Equiv.Perm.sum_cycleType]

theorem mem_classes : M ∈ classes N ↔ positive M ∧ M.sum = N := by
  constructor
  · intro h
    obtain ⟨π,rfl⟩ := representative h
    exact ⟨profile_pos π,profile_sum π⟩
  rintro ⟨hp,hs⟩
  let A := M.filter (fun n => 2 ≤ n)
  let B := M.filter (fun n => ¬2 ≤ n)
  have he : A+B = M := Multiset.filter_add_not (fun n => 2 ≤ n) M
  have hb : B = Multiset.replicate B.card 1 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl,fun j hj => ?_⟩
    obtain ⟨ht,hu⟩ := Multiset.mem_filter.mp hj
    have := hp j ht
    omega
  have hsum : A.sum + B.card = N := by
    have h := congrArg Multiset.sum he
    rw [Multiset.sum_add,hs,hb,Multiset.sum_replicate,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨π,hπ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin N) (m := A)).mpr
    ⟨by rw [Fintype.card_fin];omega,fun _ ha => (Multiset.mem_filter.mp ha).2⟩
  refine mem_image.mpr ⟨π,mem_univ _,?_⟩
  rw [profile_eq,hπ,show N - A.sum = B.card by omega,← hb,he]

theorem positive_cons : positive (j ::ₘ M) ↔ 0 < j ∧ positive M := by
  simp [positive]

theorem positive_add : positive (M+U) ↔ positive M ∧ positive U := by
  simp only [positive,Multiset.mem_add,or_imp,forall_and]

theorem class_cons (hj : 0 < j) (hu : U ∈ classes N) : j ::ₘ U ∈ classes (j+N) :=
  mem_classes.mpr ⟨positive_cons.mpr ⟨hj,(mem_classes.mp hu).1⟩, by
    rw [Multiset.sum_cons,(mem_classes.mp hu).2]⟩

theorem class_add (hm : M ∈ classes k) (hu : U ∈ classes N) : M+U ∈ classes (k+N) :=
  mem_classes.mpr ⟨positive_add.mpr ⟨(mem_classes.mp hm).1,(mem_classes.mp hu).1⟩, by
    rw [Multiset.sum_add,(mem_classes.mp hm).2,(mem_classes.mp hu).2]⟩

theorem class_le (h : M ∈ classes N) (hj : j ∈ M) : j ≤ N := by
  rw [← (mem_classes.mp h).2,← Multiset.cons_erase hj,Multiset.sum_cons]
  exact Nat.le_add_right _ _

theorem shape_size (h : positive M) : M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons j M ih =>
    obtain ⟨hj,hm⟩ := positive_cons.mp h
    rw [Multiset.card_cons,Multiset.sum_cons];have := ih hm;omega

theorem class_erase (h : M ∈ classes N) (hj : j ∈ M) : M.erase j ∈ classes (N-j) := by
  obtain ⟨hp,hs⟩ := mem_classes.mp h
  have he := Multiset.cons_erase hj
  rw [← he,Multiset.sum_cons] at hs
  exact mem_classes.mpr ⟨fun _ ht => hp _ (Multiset.mem_of_mem_erase ht),by omega⟩

end Dilute
