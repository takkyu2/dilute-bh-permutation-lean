module

public import Gas.Extract
public import Gas.Lift

/-!
# Encoding finite cycle counts and mixed binomial moments
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

abbrev Counts (k : ℕ) := Fin k → ℕ

def lengthOf (i : Fin k) := i.val + 1
def counts (k : ℕ) (M : Shape) : Counts k := fun i => M.count (lengthOf i)
def bag (v : Counts k) : Shape := ∑ i, Multiset.replicate (v i) (lengthOf i)

theorem length_pos (i : Fin k) : 0 < lengthOf i := Nat.succ_pos _
theorem length_le (i : Fin k) : lengthOf i ≤ k := i.isLt
theorem length_inj : Function.Injective (@lengthOf k) := fun _ _ h =>
  Fin.ext (Nat.succ.inj h)

variable (v : Counts k) {M : Shape} {j : ℕ}

theorem bag_count (j : ℕ) :
    (bag v).count j = ∑ i, if lengthOf i = j then v i else 0 := by
  change (Multiset.sum (univ.val.map fun i => Multiset.replicate (v i) (lengthOf i))).count j = _
  rw [Multiset.count_sum,sum_map_val]
  simp only [Multiset.count_replicate]

@[simp] theorem counts_bag : counts k (bag v) = v := by
  ext i
  simp only [counts,bag_count,length_inj.eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem bag_subset : (bag v).toFinset ⊆ univ.image (@lengthOf k) := by
  intro j hj
  by_contra hn
  have h (i : Fin k) : lengthOf i ≠ j := fun h => hn (mem_image.mpr ⟨_,mem_univ _,h⟩)
  have he := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
  simp [bag_count,h] at he

theorem bag_positive : positive (bag v) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp (bag_subset v (Multiset.mem_toFinset.mpr hj))
  exact length_pos i

theorem bag_class : bag v ∈ classes (bag v).sum := mem_classes.mpr ⟨bag_positive v,rfl⟩

theorem bag_counts (hm : positive M) (k : ℕ) : bag (counts k M) = short k M := by
  refine Multiset.ext.mpr fun j => ?_
  by_cases h : j ∈ univ.image (@lengthOf k)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hh := congrFun (counts_bag (counts k M)) i
    simpa [counts,short,Multiset.count_filter,length_le i] using hh
  rw [Multiset.count_eq_zero.mpr (fun ht =>
    h (bag_subset _ (Multiset.mem_toFinset.mpr ht)))]
  symm
  rw [Multiset.count_eq_zero]
  intro ht
  obtain ⟨hj,hk⟩ := Multiset.mem_filter.mp ht
  have hp := hm j hj
  exact h (mem_image.mpr ⟨⟨j-1,by omega⟩,mem_univ _,by simp [lengthOf];omega⟩)

theorem bag_selections (M : Shape) :
    selections (bag v) M = ∏ i, (counts k M i).choose (v i) := by
  rw [selections_extend (bag_subset v),prod_image length_inj.injOn]
  exact prod_congr rfl fun i _ => congrArg (Nat.choose (counts k M i)) (congrFun (counts_bag v) i)

theorem bag_size :
    stabilizerSize (bag v) = ∏ i, (lengthOf i)^(v i) * (v i).factorial := by
  rw [stabilizerSize,symfac_extend (bag_subset v),prod_image length_inj.injOn,
    prod_mul_distrib,bag,Multiset.prod_sum]
  refine congrArg₂ (· * ·) (prod_congr rfl fun _ _ => Multiset.prod_replicate _ _) ?_
  exact prod_congr rfl fun i _ => congrArg Nat.factorial (congrFun (counts_bag v) i)

def productMap (f : ℕ → ℝ) : Multiplicative Shape →* ℝ where
  toFun T := (T.toAdd.map f).prod
  map_one' := by simp
  map_mul' T U := by simp

theorem free_bag (L : ℕ) (t : ℝ) :
    freeFactor L t (bag v) = ∏ i, traceOne L (lengthOf i*t) ^ v i := by
  let f := fun j : ℕ => traceOne L (j*t)
  have hs : Multiplicative.ofAdd (bag v) = ∏ i, Multiplicative.ofAdd (Multiset.replicate (v i) (lengthOf i)) := by
    simp [bag]
  have hh := congrArg (productMap f) hs
  rw [map_prod] at hh
  change ((bag v).map f).prod = ∏ i, ((Multiset.replicate (v i) (lengthOf i)).map f).prod at hh
  simp only [Multiset.map_replicate,Multiset.prod_replicate] at hh
  unfold freeFactor
  dsimp only [f] at hh
  exact hh

def binomial (v c : Counts k) := ∏ i, ((c i).choose (v i) : ℝ)

theorem binomial_nn (c : Counts k) : 0 ≤ binomial v c := prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem Central.binomial {p : Perm N → ℝ} (h : Central p) (hk : (bag v).sum ≤ N)
    (e : Slots N (bag v).sum) (σ : Perm (bag v).sum) (hs : profile σ = bag v) :
    E N (fun M => binomial v (counts k M) * density p M) = weight (bag v) * named p e σ := by
  have hh := h.factorial e σ hk
  simp only [hs,bag_selections,Nat.cast_prod] at hh
  exact hh

end Dilute
