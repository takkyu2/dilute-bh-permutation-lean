module

public import Gas.Deletion
public import Gas.TrialTail

/-!
# Partial row expansions of a determinant
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Route
variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {X Y K I R : Finset α} {i j : α}

def eye (i : α) := (1 : Matrix α α ℝ) i

def pick (K : Finset α) (f g : α → α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i => if i ∈ K then f i else g i

omit [Fintype α] in
theorem pick_apply (K : Finset α) (f g : α → α → ℝ) (i) :
    pick K f g i = if i ∈ K then f i else g i := rfl

omit [Fintype α] in
theorem pick_none (f : α → α → ℝ) : pick ∅ f eye = 1 := by
  ext i j
  rw [pick_apply,ite_eq_right (notMem_empty _)]
  rfl

theorem pick_add (K : Finset α) (f g : α → α → ℝ) :
    (pick K (f + g) g).det = ∑ T ∈ K.powerset, (pick T f g).det := by
  induction K using Finset.induction_on generalizing g with
  | empty =>
    simp only [powerset_empty,sum_singleton]
    congr 1
  | @insert i K hi ih =>
    rw [sum_powerset_insert hi,← ih]
    let q := Function.update g i (f i)
    have he : (∑ T ∈ K.powerset, (pick (insert i T) f g).det) =
        (pick K (f + q) q).det := by
      rw [ih]
      apply sum_congr rfl
      intro T ht
      have hn : i ∉ T := fun h => hi (mem_powerset.mp ht h)
      congr 1
      ext j k
      by_cases h : j = i
      · simp [pick_apply,h,q,hn]
      simp [pick_apply,h,q]
    rw [he]
    let A := pick K (f+g) g
    have h1 : pick (insert i K) (f+g) g = A.updateRow i (f i + g i) := by
      ext j k
      by_cases h : j = i
      · simp [h,pick_apply]
      rw [updateRow_ne h]
      simp [A,pick_apply,h]
    have h2 : pick K (f + q) q = A.updateRow i (f i) := by
      ext j k
      by_cases h : j = i
      · simp [h,pick_apply,q,hi]
      rw [updateRow_ne h]
      simp [A,pick_apply,h,q]
    have h3 : A.updateRow i (g i) = A := by
      ext j k
      by_cases h : j = i
      · simp [h,A,pick_apply,hi]
      rw [updateRow_ne h]
    rw [h1,h2,det_updateRow_add,h3,add_comm]

theorem zero_kernel {A : Matrix α α ℝ} {u : α → ℝ} (hu : A *ᵥ u = 0) (hn : u ≠ 0) :
    A.det = 0 := by
  by_contra h
  apply hn
  have he := congrArg (fun v => A.adjugate *ᵥ v) hu
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at he
  exact (smul_eq_zero.mp he).resolve_left h

def Closed (π : Equiv.Perm α) (K : Finset α) := ∀ i, π i ∈ K ↔ i ∈ K

def shift (π : Equiv.Perm α) (i : α) := -eye (π i)
def coeff (π : Equiv.Perm α) (K : Finset α) := (pick K (shift π) eye).det

theorem coeff_empty (π : Equiv.Perm α) : coeff π ∅ = 1 := by rw [coeff,pick_none,det_one]

omit [Fintype α] in
theorem forward_closed (h : ∀ i ∈ K, π i ∈ K) : Closed π K := by
  have he : K.image π = K :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (by rw [card_image_of_injective _ π.injective])
  intro i
  refine ⟨fun hi => ?_,h i⟩
  obtain ⟨j,hj,hij⟩ := mem_image.mp (show π i ∈ K.image π by rwa [he])
  rwa [← π.injective hij]

theorem coeff_closed (h : coeff π K ≠ 0) : Closed π K := by
  apply forward_closed
  intro i hi
  by_contra hn
  let A := pick K (shift π) eye
  have hn' : i ≠ π i := fun he => hn (he ▸ hi)
  have he : A i = -A (π i) := by simp [A,pick_apply,hi,hn,shift]
  have hz : (A.updateRow i (A (π i))).det = 0 :=
    det_zero_of_row_eq hn' (by rw [updateRow_self,updateRow_ne hn'.symm])
  have hu : A.updateRow i ((-1:ℝ) • A (π i)) = A := by
    ext j k
    by_cases hh : j = i
    · subst j;rw [updateRow_self,neg_one_smul,← he]
    rw [updateRow_ne hh]
  apply h
  change A.det = 0
  conv_lhs => rw [← hu,det_updateRow_smul,hz,mul_zero]

theorem cancel (h : Closed π K) (hk : K.Nonempty) :
    (∑ T ∈ K.powerset, coeff π T) = 0 := by
  rw [show (∑ T ∈ K.powerset, coeff π T) =
    (pick K (shift π + eye) eye).det from (pick_add K _ _).symm]
  let u (i : α) := flag (i ∈ K)
  apply zero_kernel (u:=u)
  · ext i
    rw [mulVec,pick_apply]
    by_cases hi : i ∈ K
    · rw [ite_eq_left hi,Pi.add_apply,shift,add_dotProduct,neg_dotProduct]
      simp [eye,dotProduct,Matrix.one_apply,u,h i]
    rw [ite_eq_right hi]
    simp [eye,dotProduct,Matrix.one_apply,u,flag,hi]
  obtain ⟨i,hi⟩ := hk
  exact fun he => by simpa [u,flag,hi] using congrFun he i

end Route

end Dilute
