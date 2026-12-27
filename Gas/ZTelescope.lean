module

public import Gas.ZRows

/-!
# Telescoping the site changes proves positivity and uniform residual ratios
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

variable {a}

theorem restore (h : a.Valid S d) (he : a.Valid S e)
    (le : ∀ j ∈ S, ∀ x, e j x ≤ d j x) (hi : i ∈ S)
    (hs : a.Stable (S.erase i)) (hr : a.Rows S) :
    let f := Function.update e i (d i)
    a.Valid S f ∧ (∀ j ∈ S, ∀ x, f j x ≤ d j x) ∧
    a.Z e S ≤ a.Z f S ∧ 8*a.t * (a.Z f S - a.Z e S) ≤ gap d e i * a.Z d S := by
  let f := Function.update e i (d i)
  have hf : a.Valid S f := by
    refine ⟨h.1,fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      simp only [f,Function.update_self]
      exact h.2 i hi
    rw [show f j = e j from Function.update_of_ne hji _ _]
    exact he.2 _ hj
  have hl (j) (hj : j ∈ S) (x) : f j x ≤ d j x := by
    by_cases hji : j = i
    · simp [hji,f]
    rw [show f j = e j from Function.update_of_ne hji _ _]
    exact le _ hj _
  refine ⟨hf,hl,?_⟩
  have hb := partial_diff (d:=f) (e:=e) a.swap hi
    (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _) a.b
  let g := fun x => (d i x - e i x) * a.Z (addPath a.c f x) (S.erase i)
  have heq : a.Z f S - a.Z e S = ∑ x, g x := by
    rw [Z,Z,hb]
    simp only [g,Z,show f i = d i from Function.update_self _ _ _]
  have hu (x) : 0 ≤ g x ∧ 8*a.t * g x ≤ (d i x - e i x) * a.Z d S := by
    have hp := sub_nonneg.mpr (le i hi x)
    by_cases hz : d i x - e i x = 0
    · simp [g,hz]
    have hv : d i x ≠ 0 := fun h0 => hz (sub_eq_zero.mpr
      (le_antisymm (h0.le.trans (he.nn hi x)) (le _ hi _)))
    have hx := hf.add hi (h.support hi hv)
    have hq := hs.mono (h.reduce (erase_subset i S)) hx fun j hj y =>
      let hj' := (mem_erase.mp hj).2
      (hf.decr _ _ hj' _).trans (hl _ hj' _)
    refine ⟨mul_nonneg hp (hs.pos hx).le,?_⟩
    unfold g
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq
      (mul_nonneg (by norm_num) a.small.le)).trans (hr.low h i hi)) hp
  change a.Z e S ≤ a.Z f S ∧ _
  refine ⟨sub_nonneg.mp (heq.symm ▸ (sum_nonneg fun x _ => (hu x).1)),?_⟩
  change 8*a.t * (a.Z f S - a.Z e S) ≤ _
  rw [heq,gap,mul_sum,sum_mul]
  exact sum_le_sum fun x _ => (hu x).2

theorem telescope (h : a.Valid S d) (he : a.Valid S e)
    (le : ∀ j ∈ S, ∀ x, e j x ≤ d j x)
    (ih : ∀ U ⊂ S, a.Stable U) (hr : a.Rows S)
    (ht : T ⊆ S) (eq : ∀ j ∈ S, j ∉ T → d j = e j) :
    a.Z e S ≤ a.Z d S ∧ 8*a.t * (a.Z d S - a.Z e S) ≤
      (∑ i ∈ T, gap d e i) * a.Z d S := by
  induction T using Finset.induction_on generalizing e with
  | empty =>
    have hg : a.Z d S = a.Z e S := partial_congr _ _ fun j hj => eq j hj (notMem_empty _)
    simp [hg]
  | @insert i T hi ht' =>
    let f := Function.update e i (d i)
    have his := ht (mem_insert_self i T)
    obtain ⟨hf,hl,hu,hb⟩ := restore h he le his (ih _ (erase_ssubset his)) hr
    have ho (j) (hj : j ∈ S) (hn : j ∉ T) : d j = f j := by
      by_cases hij : j = i
      · simp [hij,f]
      exact (eq j hj (by simpa [hij] using hn)).trans (Function.update_of_ne hij _ _).symm
    obtain ⟨h1,h2⟩ := ht' hf hl (fun _ hj => ht (mem_insert_of_mem hj)) ho
    refine ⟨hu.trans h1,?_⟩
    have hg : (∑ j ∈ T, gap d f j) = ∑ j ∈ T, gap d e j := by
      apply sum_congr rfl
      intro j hj
      have hh : j ≠ i := fun h' => hi (h' ▸ hj)
      rw [gap,gap,show f j = e j from Function.update_of_ne hh _ _]
    rw [sum_insert hi,← hg]
    change 8*a.t*(a.Z f S - a.Z e S) ≤ _ at hb
    change 8*a.t*(a.Z d S - a.Z f S) ≤ _ at h2
    linarith only [hb,h2]

theorem stable [Nonempty Ω] (a : GasData ι Ω) (S : Finset ι) : a.Stable S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hr := rows a ih
    have hs {d e} (h : a.Valid S d) (he : a.Valid S e)
        (le : ∀ j ∈ S, ∀ x, e j x ≤ d j x) :=
      telescope h he le ih hr (Subset.rfl : S ⊆ S) (fun _ hj hn => (hn hj).elim)
    exact ⟨hr,fun h he hl => (hs h he hl).1,fun h he hl => (hs h he hl).2⟩

end GasData
end Marks

end Dilute
