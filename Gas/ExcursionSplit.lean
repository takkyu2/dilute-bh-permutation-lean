module

public import Gas.Excursion

/-!
# A single swap bounds collisions of root destinations, including the cemetery state
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type} [Fintype α] [DecidableEq α]
variable {π σ : Equiv.Perm α} {S K : Finset α} {i j z : α}

omit [Fintype α] [DecidableEq α] in
theorem narrow {R : Set α} (h : Arc π R i j) : Arc π (R ∪ {i,j}) i j := by
  obtain ⟨n,hn,he,h⟩ := h
  have g : ∃ d : ℕ, 0 < d ∧ (π^d) i = j := ⟨n,hn,he⟩
  obtain ⟨hd,hj⟩ := Nat.find_spec g
  refine ⟨_,hd,hj,?_⟩
  intro t ht hl hx
  rcases hx with hx|hx
  · exact h t ht (hl.trans_le (Nat.find_min' g ⟨hn,he⟩)) hx
  rcases Set.mem_insert_iff.mp hx with hf|hf
  · apply Nat.find_min g (by omega : Nat.find g - t < Nat.find g)
    refine ⟨by omega,?_⟩
    refine Eq.trans ?_ hj
    conv_rhs => rw [show Nat.find g = Nat.find g-t+t by omega,pow_add,
      Equiv.Perm.mul_apply,hf]
  exact Nat.find_min g hl ⟨ht,hf⟩

omit [Fintype α] in
theorem split_return (hj : j ∈ S) (h : Arc π (↑S)ᶜ i j) :
    j ∈ missed (π * Equiv.swap i j) S := by
  have he : Arc π ((↑S)ᶜ ∪ {i,j}) (Equiv.swap i j j) j := by
    rw [Equiv.swap_apply_right]
    exact narrow h
  have ha := he.rewire (fun u hu => Equiv.swap_apply_of_ne_of_ne
    (fun hh => hu (Or.inr (Or.inl hh))) (fun hh => hu (Or.inr (Or.inr hh))))
  obtain ⟨n,hn,hj',ha⟩ := ha
  exact return_missed hj ⟨n,hn,hj',fun t ht hl h' => ha t ht hl (Or.inl h')⟩

omit [Fintype α] [DecidableEq α] in
theorem common_end {R : Set α} (h : Arc π R i z) (g : Arc π R j z) (ne : i ≠ j) :
    Arc π R i j ∨ Arc π R j i := by
  obtain ⟨n,hn,hn',h⟩ := h
  obtain ⟨m,hm,hm',g⟩ := g
  rcases lt_trichotomy m n with hl|rfl|hl
  · left
    refine ⟨n-m,by omega,?_,fun d hd ht => h d hd (by omega)⟩
    apply (π^m).injective
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le hl.le,hn',hm']
  · exact (ne ((π^m).injective (hn'.trans hm'.symm))).elim
  right
  refine ⟨m-n,by omega,?_,fun d hd ht => g d hd (by omega)⟩
  apply (π^n).injective
  rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le hl.le,hn',hm']

theorem collision (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (hh : dest π S i = dest π S j) :
    i ∈ missed (π * Equiv.swap i j) S ∨ j ∈ missed (π * Equiv.swap i j) S := by
  cases hc : dest π S j with
  | none =>
    have h1 := (dest_none hi).mp (hh.trans hc)
    have h2 := (dest_none hj).mp hc
    have h3 : Closed (π * Equiv.swap i j) (missed π S) := by
      intro u
      rw [Equiv.Perm.mul_apply,missed_closed π S]
      by_cases h : u = i
      · simp [h,h1,h2]
      by_cases h' : u = j
      · simp [h',h1,h2]
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact Or.inl (h3.sub (missed_sub _ _) h1)
  | some z =>
    rcases common_end (dest_iff.mp (hh.trans hc)).2 (dest_iff.mp hc).2 ne with h|h
    · exact Or.inr (split_return hj h)
    left
    rw [Equiv.swap_comm]
    exact split_return hi h

end Dilute.Route
