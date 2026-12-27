module

public import Gas.Repulsive

/-!
# Reserving precisely the remaining rows of the mean interaction bound
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

variable [Fintype Ω]

structure GasData (ι Ω : Type) [DecidableEq ι] [Fintype Ω] where
  c : Ω → Ω → ℝ
  top : ι → Ω → ℝ
  ε : ι → ι → ℝ
  I : Finset ι
  t : ℝ
  C : ℝ
  small : 0 < t
  cap : 0 < C
  repel : ∀ x y, 0 ≤ c x y
  swap : ∀ x y, c x y = c y x
  bills : ∀ i j, 0 ≤ ε i j
  symm : ∀ i j, ε i j = ε j i
  total : ∀ i ∈ I, (∑ j ∈ I.erase i, ε i j) ≤ t
  nonneg : ∀ i ∈ I, ∀ x, 0 ≤ top i x
  floor : ∀ i ∈ I, 16*t ≤ ∑ x, top i x
  peak : ∀ i ∈ I, ∑ x, top i x ≤ C
  mean : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, top j x ≠ 0 →
    (∑ y, top i y * c y x) ≤ ε i j

namespace GasData
variable (a : GasData ι Ω) {d e : ι → Ω → ℝ}

def b := 4*a.t

theorem bp : 0 < a.b := mul_pos (by norm_num) a.small

def Valid (S : Finset ι) (d : ι → Ω → ℝ) : Prop :=
  S ⊆ a.I ∧ ∀ i ∈ S, (∀ x, 0 ≤ d i x) ∧ (∀ x, d i x ≤ a.top i x) ∧
    15*a.t + ∑ j ∈ S.erase i, a.ε i j ≤ ∑ x, d i x

theorem initial : a.Valid a.I a.top := by
  refine ⟨Subset.rfl,fun i hi => ⟨a.nonneg i hi,fun _ => le_rfl,?_⟩⟩
  linarith only [a.floor i hi,a.total i hi]

def gap (d e : ι → Ω → ℝ) (i : ι) := ∑ x, (d i x - e i x)

variable {a}

theorem Valid.nn (h : a.Valid S d) (hi : i ∈ S) (x) : 0 ≤ d i x := (h.2 i hi).1 x

theorem Valid.upper (h : a.Valid S d) (hi : i ∈ S) : ∑ x, d i x ≤ a.C :=
  (sum_le_sum fun x _ => (h.2 i hi).2.1 x).trans (a.peak i (h.1 hi))

theorem Valid.lower (h : a.Valid S d) (hi : i ∈ S) : 15*a.t ≤ ∑ x, d i x :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => a.bills _ _)).trans (h.2 i hi).2.2

theorem Valid.support (h : a.Valid S d) (hi : i ∈ S) {x} (hx : d i x ≠ 0) : a.top i x ≠ 0 :=
  ((lt_of_le_of_ne (h.nn hi x) hx.symm).trans_le ((h.2 i hi).2.1 x)).ne'

theorem Valid.reduce (h : a.Valid S d) (ht : T ⊆ S) : a.Valid T d := by
  refine ⟨ht.trans h.1,fun i hi => ⟨h.nn (ht hi),(h.2 i (ht hi)).2.1,?_⟩⟩
  exact (add_le_add_right (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i ht)
    (fun _ _ _ => a.bills i _)) _).trans (h.2 i (ht hi)).2.2

theorem Valid.shrink (h : a.Valid S d) (hi : i ∈ S) {x} (hx : a.top i x ≠ 0)
    (hj : j ∈ S.erase i) :
    gap d (addPath a.c d x) j ≤ a.ε j i := by
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  apply le_trans _ (a.mean j (h.1 hj) i (h.1 hi) hn x hx)
  apply sum_le_sum
  intro y _
  apply le_trans _ (mul_le_mul_of_nonneg_right ((h.2 j hj).2.1 y) (a.repel _ _))
  unfold addPath
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a.c y x)) (h.nn hj y)]

theorem Valid.add (h : a.Valid S d) (hi : i ∈ S) {x} (hx : a.top i x ≠ 0) :
    a.Valid (S.erase i) (addPath a.c d x) := by
  refine ⟨(erase_subset _ _).trans h.1,fun j hj => ?_⟩
  have h' := (mem_erase.mp hj).2
  refine ⟨fun _ => mul_nonneg (h.nn h' _) (Real.exp_pos _).le,fun y =>
    (mul_le_of_le_one_right (h.nn h' y) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (a.repel y x)))).trans ((h.2 j h').2.1 y),?_⟩
  have he := h.shrink hi hx hj
  rw [gap,sum_sub_distrib] at he
  have hb := (h.2 j h').2.2
  have hij : i ∈ S.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
  rw [erase_right_comm]
  linarith only [he,hb,add_sum_erase (S.erase j) (a.ε j) hij]

theorem Valid.budget (h : a.Valid S d) (hi : i ∈ S) {x} (hx : a.top i x ≠ 0) :
    (∑ j ∈ S.erase i, gap d (addPath a.c d x) j) ≤ a.t := by
  apply le_trans _ (a.total i (h.1 hi))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i h.1)
    (fun _ _ _ => a.bills i _))
  exact sum_le_sum fun j hj => (h.shrink hi hx hj).trans_eq (a.symm _ _)

theorem Valid.decr (h : a.Valid S d) (x) (j) (hj : j ∈ S) (y) : addPath a.c d x j y ≤ d j y :=
  mul_le_of_le_one_right (h.nn hj y) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (a.repel y x)))

end GasData

end Marks

end Dilute
