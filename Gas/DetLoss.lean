module

public import Gas.DetRows

/-!
# An exact summation over all candidate sets of missed edges
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

omit [Fintype α] in
theorem Closed.union (h : Closed π K) (g : Closed π T) : Closed π (K ∪ T) := by
  intro i
  simp only [mem_union,h i,g i]

omit [Fintype α] in
theorem Closed.diff (h : Closed π K) (g : Closed π T) : Closed π (K \ T) := by
  intro i
  simp only [mem_sdiff,h i,g i]

def missed (π : Equiv.Perm α) (S : Finset α) :=
  S.filter (fun i => ∃ T ⊆ S, Closed π T ∧ i ∈ T)

omit [Fintype α] in
theorem missed_sub (π : Equiv.Perm α) (S : Finset α) : missed π S ⊆ S := filter_subset _ _

omit [Fintype α] in
theorem Closed.sub (h : Closed π T) (ht : T ⊆ S) : T ⊆ missed π S :=
  fun _ hi => mem_filter.mpr ⟨ht hi,T,ht,h,hi⟩

omit [Fintype α] in
theorem missed_closed (π : Equiv.Perm α) (S : Finset α) : Closed π (missed π S) := by
  apply forward_closed
  intro i hi
  obtain ⟨T,ht,hg,he⟩ := (mem_filter.mp hi).2
  exact hg.sub ht ((hg i).mpr he)

theorem det_exact (h : Closed π K) (hk : K ⊆ S) :
    (∑ T ∈ (S \ K).powerset, coeff π T) = flag (missed π S = K) := by
  have hs := h.sub hk
  have he : (∑ T ∈ (missed π S \ K).powerset, coeff π T) =
      ∑ T ∈ (S \ K).powerset, coeff π T := by
    apply sum_subset (powerset_mono.mpr (sdiff_subset_sdiff (missed_sub π S) (Subset.refl K)))
    intro T ht hn
    by_contra hc
    apply hn
    have hu := mem_powerset.mp ht
    have hh := (coeff_closed hc).sub (hu.trans sdiff_subset)
    exact mem_powerset.mpr fun i hi => mem_sdiff.mpr ⟨hh hi,(mem_sdiff.mp (hu hi)).2⟩
  rw [← he]
  by_cases h' : missed π S = K
  · simp [h',coeff_empty,flag]
  rw [cancel ((missed_closed π S).diff h)
    (sdiff_nonempty.mpr fun hu => h' (Subset.antisymm hu hs))]
  simp [flag,h']

omit [Fintype α] in
theorem regroup (S : Finset α) (f : Finset α → Finset α → ℝ) :
    (∑ K ∈ S.powerset, ∑ T ∈ (S \ K).powerset, f K T) =
      ∑ U ∈ S.powerset, ∑ T ∈ U.powerset, f (U \ T) T := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 ∪ p.2,p.2⟩) (fun p _ => ⟨p.1 \ p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_powerset] at *
  · exact ⟨union_subset h.1 (h.2.trans sdiff_subset),subset_union_right⟩
  · exact ⟨sdiff_subset.trans h.1,fun i hi =>
      mem_sdiff.mpr ⟨h.1 (h.2 hi),fun hh => (mem_sdiff.mp hh).2 hi⟩⟩
  · congr 1
    ext i
    simp only [mem_sdiff,mem_union]
    have hh := fun hi : i ∈ b => (mem_sdiff.mp (h.2 hi)).2
    tauto
  · congr 1
    exact sdiff_union_of_subset h.2
  congr 1
  ext i
  simp only [mem_sdiff,mem_union]
  have hh := fun hi : i ∈ b => (mem_sdiff.mp (h.2 hi)).2
  tauto

def contribution (π : Equiv.Perm α) (S K : Finset α) (F : Finset α → ℝ) :=
  flag (Closed π K) * ∑ T ∈ (S \ K).powerset, coeff π T * F (K ∪ T)

theorem exact_sum (π : Equiv.Perm α) (S : Finset α) (F : Finset α → ℝ) :
    (∑ K ∈ S.powerset, contribution π S K F) = F ∅ := by
  simp only [contribution,mul_sum]
  rw [regroup]
  have he (U : Finset α) :
      (∑ T ∈ U.powerset, flag (Closed π (U \ T)) * (coeff π T * F (U \ T ∪ T))) =
        (flag (Closed π U) * F U) * ∑ T ∈ U.powerset, coeff π T := by
    rw [mul_sum]
    apply sum_congr rfl
    intro T ht
    have h := sdiff_union_of_subset (mem_powerset.mp ht)
    by_cases hc : coeff π T = 0
    · simp [hc]
    have g := coeff_closed hc
    have hh : Closed π (U \ T) ↔ Closed π U :=
      ⟨fun e => h ▸ e.union g,fun e => e.diff g⟩
    rw [h,hh]; ring
  simp_rw [he]
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [flag,Closed,coeff_empty]
  intro U _ hu
  by_cases hg : Closed π U
  · rw [cancel hg (nonempty_iff_ne_empty.mpr hu),mul_zero]
  simp [flag,hg]

end Dilute.Route
