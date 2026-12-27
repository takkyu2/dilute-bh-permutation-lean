module

public import Gas.WeakGas
public import Gas.PartialZ

/-!
# Insertion bounds in the alternating expansion
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

variable [Fintype ι] [Fintype Ω]
namespace GasData
variable (a : GasData ι Ω) {d e : ι → Ω → ℝ}

def Z (d : ι → Ω → ℝ) (S : Finset ι) := partialZ a.c a.b d S

structure Rows (S : Finset ι) : Prop where
  pos : ∀ {d}, a.Valid S d → 0 < a.Z d S
  low : ∀ {d}, a.Valid S d → ∀ i ∈ S, 8*a.t * a.Z d (S.erase i) ≤ a.Z d S
  high : ∀ {d}, a.Valid S d → ∀ i ∈ S, a.Z d S ≤ a.C * a.Z d (S.erase i)

structure Stable (S : Finset ι) : Prop extends a.Rows S where
  mono : ∀ {d e}, a.Valid S d → a.Valid S e → (∀ i ∈ S, ∀ x, e i x ≤ d i x) →
    a.Z e S ≤ a.Z d S
  loss : ∀ {d e}, a.Valid S d → a.Valid S e → (∀ i ∈ S, ∀ x, e i x ≤ d i x) →
    8*a.t * (a.Z d S - a.Z e S) ≤ (∑ i ∈ S, gap d e i) * a.Z d S

variable {a}
theorem compare_added (h : a.Valid S d) (hi : i ∈ S) (hs : a.Stable (S.erase i))
    {x} (hx : a.top i x ≠ 0) :
    7/8 * a.Z d (S.erase i) ≤ a.Z (addPath a.c d x) (S.erase i) ∧
      a.Z (addPath a.c d x) (S.erase i) ≤ a.Z d (S.erase i) := by
  have hv := h.reduce (erase_subset i S)
  have he := h.add hi hx
  have hr := hs.loss hv he (hv.decr x)
  have hp := hs.pos hv
  have hl := hr.trans (mul_le_mul_of_nonneg_right (h.budget hi hx) hp.le)
  refine ⟨?_,hs.mono hv he (hv.decr x)⟩
  apply le_of_mul_le_mul_left _ a.small
  linarith only [hl]

theorem row_split (h : a.Valid S d) (hi : i ∈ S) (hs : a.Stable (S.erase i)) :
    8*a.t * a.Z d (S.erase i) ≤ a.Z d S ∧ a.Z d S ≤ a.C * a.Z d (S.erase i) := by
  let U := a.Z d (S.erase i)
  have hp : 0 < U := hs.pos (h.reduce (erase_subset i S))
  let f (x) := d i x * a.Z (addPath a.c d x) (S.erase i)
  have he : a.Z d S = -a.b*U + ∑ x, f x := by
    conv_lhs => rw [← insert_erase hi]
    exact partial_insert a.swap (notMem_erase _ _) _ _
  have hu (x) : d i x * (7/8 * U) ≤ f x ∧ f x ≤ d i x * U := by
    by_cases hx : d i x = 0
    · simp [f,hx]
    have hk := compare_added h hi hs (h.support hi hx)
    exact ⟨mul_le_mul_of_nonneg_left hk.1 (h.nn hi _),
      mul_le_mul_of_nonneg_left hk.2 (h.nn hi _)⟩
  have hl : 15*a.t * (7/8 * U) ≤ ∑ x, f x := by
    apply (mul_le_mul_of_nonneg_right (h.lower hi) (by positivity : 0 ≤ 7/8 * U)).trans
    rw [sum_mul]
    exact sum_le_sum fun x _ => (hu x).1
  have hh : ∑ x, f x ≤ a.C * U := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.upper hi) hp.le)
    rw [sum_mul]
    exact sum_le_sum fun x _ => (hu x).2
  rw [he,b]
  change 8*a.t*U ≤ _ ∧ _ ≤ a.C*U
  constructor <;> linarith only [hl,hh,mul_pos a.small hp]

theorem rows [Nonempty Ω] (a : GasData ι Ω)
    (ih : ∀ T ⊂ S, a.Stable T) : a.Rows S := by
  have hb {d} (h : a.Valid S d) (i) (hi : i ∈ S) :=
    row_split h hi (ih _ (erase_ssubset hi))
  refine ⟨?_,fun h i hi => (hb h i hi).1,fun h i hi => (hb h i hi).2⟩
  intro d h
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [Z,partial_empty];exact zero_lt_one
  have hp := (ih _ (erase_ssubset hi)).pos (h.reduce (erase_subset _ _))
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) a.small) hp) (hb h i hi).1

end GasData
end Marks

end Dilute
