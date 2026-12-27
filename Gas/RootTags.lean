module

public import Gas.Excursion

/-!
# Cutting each tagged excursion at its first root slot
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type} [Fintype α] [DecidableEq α]
variable {π σ : Equiv.Perm α} {S K : Finset α} {i j z : α}

variable {e d : γ ↪ α} {ρ : Equiv.Perm γ}

def Distinct (e : γ ↪ α) (π : Equiv.Perm α) (S : Finset α) : Prop :=
  (∀ i, dest π S (e i) ≠ none) ∧ Function.Injective (fun i => dest π S (e i))

def Arrives (e d : γ ↪ α) (π : Equiv.Perm α) (S : Finset α) : Prop :=
  ∀ i, dest π S (e i) = some (d i)

omit [DecidableEq α] in
theorem Distinct.routes (h : Distinct e π S) : ∃ d, Arrives e d π S := by
  have hh (i : γ) : ∃ z, dest π S (e i) = some z := Option.ne_none_iff_exists'.mp (h.1 i)
  choose g hg using hh
  have hi : Function.Injective g := fun i j he => h.2
    ((hg i).trans ((congrArg some he).trans (hg j).symm))
  exact ⟨⟨g,hi⟩,hg⟩

omit [DecidableEq α] in
theorem Arrives.unique (h : Arrives e d π S) {d' : γ ↪ α} (h' : Arrives e d' π S) :
    d = d' := Function.Embedding.ext fun i => Option.some.inj ((h i).symm.trans (h' i))

omit [DecidableEq α] in
theorem Arrives.distinct (h : Arrives e d π S) : Distinct e π S :=
  ⟨fun i => by simp [h i],fun i j he => d.injective
    (Option.some.inj ((h i).symm.trans (he.trans (h j))))⟩

omit [DecidableEq α] in
theorem Arrives.out (h : Arrives e d π S) (i) : d i ∉ S := (dest_iff.mp (h i)).1

omit [DecidableEq α] in
theorem Arrives.leading (h : Arrives e d π S) (i : γ) :
    Arc π (Set.range e ∪ Set.range d) (e i) (d i) := by
  obtain ⟨hz,n,hn,he,ha⟩ := dest_iff.mp (h i)
  refine ⟨_,hn,he,?_⟩
  intro t ht hl hx
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩
  · have hb : Hit π S (e j) (d i) := by
      rw [hj]
      refine ⟨hz,n-t,by omega,?_,fun u hu hu' => ?_⟩
      · rw [← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hl.le,he]
      rw [← Equiv.Perm.mul_apply,← pow_add]
      exact ha _ (by omega) (by omega)
    have he' := d.injective (Option.some.inj ((h j).symm.trans (dest_iff.mpr hb)))
    have hh : (π^(n-t)) (e i) = d i := by
      rw [he'] at hj
      conv_lhs => rw [hj,← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hl.le]
      exact he
    exact ha _ (by omega : 0 < n-t) (by omega) (by rw [hh];exact hz)
  apply ha t ht hl
  rw [← hj];exact h.out j

omit [Fintype α] [DecidableEq α] in
theorem join_arcs {E R : Set α} (h : Arc π (E ∪ R) i z) (g : Arc π (E ∪ R) z j)
    (hz : z ∉ E) : Arc π E i j := by
  obtain ⟨n,hn,he,h⟩ := h
  obtain ⟨m,hm,he',g⟩ := g
  refine ⟨m+n,by omega,by rw [pow_add,Equiv.Perm.mul_apply,he,he'],?_⟩
  intro k hk hl hh
  rcases lt_trichotomy k n with h1|rfl|h1
  · exact h k hk h1 (Or.inl hh)
  · exact hz (he ▸ hh)
  rw [show k = (k-n)+n by omega,pow_add,Equiv.Perm.mul_apply,he] at hh
  exact g (k-n) (by omega) (by omega) (Or.inl hh)

omit [DecidableEq α] in
theorem Arrives.trailing (h : Arrives e d π S) (hi : ∀ i, e i ∈ S) (hp : Induces e π ρ)
    (i : γ) : Arc π (Set.range e ∪ Set.range d) (d i) (e (ρ i)) := by
  have ho (a b) : d a ≠ e b := fun hh => h.out a (by rw [hh];exact hi b)
  obtain ⟨x,hx,ha⟩ := arc_exists π
    (show d i ∈ Set.range e ∪ Set.range d from Or.inr ⟨i,rfl⟩)
  rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hu := join_arcs (h.leading i) ha (fun ⟨j,hj⟩ => ho i j hj.symm)
    rw [← hu.target (hp i) ⟨j,rfl⟩ ⟨ρ i,rfl⟩]
    exact ha
  exact (ho i j (ha.source (h.leading j) (Or.inr ⟨i,rfl⟩) (Or.inl ⟨j,rfl⟩))).elim

theorem Arrives.swap (h : Arrives e d π S) (hi : ∀ i, e i ∈ S)
    (hp : Induces e π ρ) (i j : γ) [DecidableEq γ] :
    Induces e (π * Equiv.swap (d i) (d j)) (ρ * Equiv.swap i j) := by
  let σ := Equiv.swap (d i) (d j)
  have hu (x) (hx : x ∉ Set.range e ∪ Set.range d) : σ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (Or.inr ⟨i,h.symm⟩)) (fun h => hx (Or.inr ⟨j,h.symm⟩))
  intro l
  have hs : σ (e l) = e l := Equiv.swap_apply_of_ne_of_ne
    (fun hh => h.out i (hh ▸ hi l)) (fun hh => h.out j (hh ▸ hi l))
  have hr : σ (d l) = d (Equiv.swap i j l) := by
    simp only [σ,Equiv.swap_apply_def,d.injective.eq_iff,apply_ite d]
  refine join_arcs (z:=d l) (R:=Set.range d) (Arc.rewire ?_ hu) (Arc.rewire ?_ hu) ?_
  · rw [hs];exact h.leading l
  · rw [hr];exact h.trailing hi hp _
  rintro ⟨k,hk⟩
  exact h.out l (hk ▸ hi k)

end Dilute.Route
