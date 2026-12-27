module

public import Gas.Shapes

/-!
# Class weights and removal of one cycle
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {M U : Shape} {j : ℕ}

def symfac (M : Shape) := ∏ i ∈ M.toFinset, (M.count i).factorial
def stabilizerSize (M : Shape) := M.prod * symfac M
def weight (M : Shape) : ℝ := (stabilizerSize M : ℝ)⁻¹

theorem symfac_extend {I : Finset ℕ} (h : M.toFinset ⊆ I) :
    symfac M = ∏ i ∈ I, (M.count i).factorial := by
  refine prod_subset h fun i _ hi => ?_
  rw [Multiset.count_eq_zero.mpr (by simpa using hi),Nat.factorial_zero]

theorem symfac_cons (M : Shape) (j : ℕ) :
    symfac (j ::ₘ M) = (M.count j+1)*symfac M := by
  let I := insert j M.toFinset
  have h : j ∈ I := mem_insert_self _ _
  rw [symfac_extend (M := M) (subset_insert j _),symfac,Multiset.toFinset_cons,
    ← mul_prod_erase _ _ h,← mul_prod_erase I (fun i => (M.count i).factorial) h,
    Multiset.count_cons_self,Nat.factorial_succ,mul_assoc]
  congr 2
  exact prod_congr rfl fun i hi => by rw [Multiset.count_cons,ite_eq_right (mem_erase.mp hi).1,add_zero]

theorem size_cons (M : Shape) (j : ℕ) :
    stabilizerSize (j ::ₘ M) = j * (M.count j + 1) * stabilizerSize M := by
  simp only [stabilizerSize,Multiset.prod_cons,symfac_cons];ring

@[simp] theorem size_empty : stabilizerSize 0 = 1 := by simp [stabilizerSize,symfac]
@[simp] theorem weight_empty : weight 0 = 1 := by simp [weight]

theorem size_positive (hp : positive M) : 0 < stabilizerSize M :=
  Nat.mul_pos (Multiset.prod_pos hp) (prod_pos fun _ _ => Nat.factorial_pos _)

theorem weight_pos (hp : positive M) : 0 < weight M :=
  inv_pos.mpr (Nat.cast_pos.mpr (size_positive hp))

theorem weight_nn (M : Shape) : 0 ≤ weight M := by unfold weight;positivity

theorem weight_cons (M : Shape) (hj : 0 < j) :
    weight (j ::ₘ M) * (j * ((M.count j:ℝ)+1)) = weight M := by
  simp only [weight,size_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem weight_add (hp : positive M) (U : Shape) : weight (M+U) ≤ weight M * weight U := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons j M ih =>
    obtain ⟨hj,hm⟩ := positive_cons.mp hp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < j * ((M.count j:ℝ)+1))
    rw [mul_right_comm _ (weight U),weight_cons M hj,Multiset.cons_add]
    refine le_trans ?_ ((weight_cons (M+U) hj).le.trans (ih hm))
    apply mul_le_mul_of_nonneg_left _ (weight_nn _)
    rw [Multiset.count_add,Nat.cast_add]
    gcongr;linarith [Nat.cast_nonneg (α := ℝ) (U.count j)]

theorem size_replicate (M : Shape) (h : 1 ∉ M) (k : ℕ) :
    stabilizerSize (M + Multiset.replicate k 1) = k.factorial * stabilizerSize M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ,Multiset.add_cons,size_cons,ih,Multiset.count_add,
      Multiset.count_eq_zero.mpr h,Multiset.count_replicate_self,Nat.factorial_succ]
    ring

theorem size_card (h : M ∈ classes N) :
    (univ.filter (fun π : Perm N => profile π = M)).card * stabilizerSize M = N.factorial := by
  obtain ⟨π,rfl⟩ := representative h
  have he : (univ.filter (fun σ : Perm N => profile σ = profile π)) =
      (univ.filter (fun σ : Perm N => σ.cycleType = π.cycleType)) := by
    ext σ;simp only [mem_filter,← profile_conj,← Equiv.Perm.isConj_iff_cycleType_eq]
  have hn : 1 ∉ π.cycleType := fun h => (lt_irrefl _) (Equiv.Perm.one_lt_of_mem_cycleType h)
  have hh := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) π.cycleType
  rw [ite_eq_left ⟨π.sum_cycleType_le,fun _ => Equiv.Perm.two_le_of_mem_cycleType⟩,
    Fintype.card_fin,mul_assoc (Nat.factorial _)] at hh
  rw [he,profile_eq,size_replicate _ hn]
  exact hh

theorem profile_card (h : M ∈ classes N) :
    ((univ.filter (fun π : Perm N => profile π = M)).card : ℝ) = order N * weight M := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (size_positive (mem_classes.mp h).1)
  rw [weight,← div_eq_mul_inv,eq_div_iff hp.ne',order_eq]
  exact_mod_cast size_card h

end Dilute
