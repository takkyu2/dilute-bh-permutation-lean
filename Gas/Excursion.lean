module

public import Gas.DetTail

/-!
# Destinations at the first subsequent root visit
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type} [Fintype α] [DecidableEq α]
variable {π σ : Equiv.Perm α} {S K : Finset α} {i j z : α}

def Hit (π : Equiv.Perm α) (S : Finset α) (i z : α) := z ∉ S ∧ Arc π (↑S)ᶜ i z

def dest (π : Equiv.Perm α) (S : Finset α) (i : α) : Option α :=
  if h : ∃ z, Hit π S i z then some h.choose else none

omit [DecidableEq α] in
theorem dest_iff : dest π S i = some z ↔ Hit π S i z := by
  unfold dest
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun hz =>
      h.choose_spec.2.target hz.2 h.choose_spec.1 hz.1⟩
  next h => exact iff_of_false (by simp) (fun hz => h ⟨z,hz⟩)

omit [DecidableEq α] in
theorem hit_none : dest π S i = none ↔ ¬∃ z, Hit π S i z := by
  unfold dest
  split <;> simp_all

omit [Fintype α] [DecidableEq α] in
theorem Closed.power (h : Closed π K) (i : α) (n : ℕ) : (π^n) i ∈ K ↔ i ∈ K := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih]

omit [Fintype α] in
theorem first_root (h : ∃ n : ℕ, 0 < n ∧ (π^n) i ∉ S) : ∃ z, Hit π S i z := by
  obtain ⟨hn,hs⟩ := Nat.find_spec h
  exact ⟨_,hs,Nat.find h,hn,rfl,fun d hd ht hh => Nat.find_min h ht ⟨hd,hh⟩⟩

theorem dest_none (hi : i ∈ S) : dest π S i = none ↔ i ∈ missed π S := by
  rw [hit_none]
  refine ⟨fun h => ?_,?_⟩
  · let T := S.filter fun j => ∀ n : ℕ, 0 < n → (π^n) j ∈ S
    have hc : Closed π T := by
      apply forward_closed
      intro j hj
      have h1 := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨by simpa using h1 1 zero_lt_one,fun n hn => ?_⟩
      simpa only [pow_succ,Equiv.Perm.mul_apply] using h1 (n+1) (Nat.succ_pos _)
    exact hc.sub (filter_subset _ _) (mem_filter.mpr ⟨hi,fun n hn =>
      Classical.byContradiction fun he => h (first_root ⟨n,hn,he⟩)⟩)
  rintro hi' ⟨z,hz,n,_,rfl,_⟩
  exact hz (missed_sub π S (((missed_closed π S).power _ _).mpr hi'))

omit [Fintype α] in
theorem return_missed (hi : i ∈ S) (h : Arc π (↑S)ᶜ i i) : i ∈ missed π S := by
  obtain ⟨n,hn,he,h⟩ := h
  let T := (range n).image (fun d => (π^d) i)
  have hh : T ⊆ S := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    rcases eq_zero_or_pos d with rfl|h'
    · simpa using hi
    exact not_not.mp (h d h' (mem_range.mp hd))
  have h0 : i ∈ T := mem_image.mpr ⟨0,mem_range.mpr hn,by simp⟩
  have hc : Closed π T := by
    apply forward_closed
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    rw [← Equiv.Perm.mul_apply,← pow_succ']
    rcases (show d+1 ≤ n from mem_range.mp hd).eq_or_lt with h'|h'
    · rwa [h',he]
    exact mem_image.mpr ⟨d+1,mem_range.mpr h',rfl⟩
  exact hc.sub hh h0

omit [DecidableEq α] in
theorem dest_rewire (hi : i ∈ S) (hs : ∀ u ∈ S, σ u = u) :
    dest (π * σ) S i = dest π S i := by
  have forward {π σ : Equiv.Perm α} {z : α} (h : ∀ u ∈ S, σ u = u) (hz : dest π S i = some z) :
      dest (π * σ) S i = some z := by
    obtain ⟨hz,ha⟩ := dest_iff.mp hz
    apply dest_iff.mpr
    refine ⟨hz,Arc.rewire ?_ (fun u hu => h u (not_not.mp hu))⟩
    rwa [h i hi]
  cases he : dest π S i with
  | some z => exact forward hs he
  | none =>
    cases hg : dest (π * σ) S i with
    | none => rfl
    | some z =>
      have hb (u) (hu : u ∈ S) : σ⁻¹ u = u := σ.symm_apply_eq.mpr (hs u hu).symm
      have hh := forward hb hg
      simp [he] at hh

end Dilute.Route
