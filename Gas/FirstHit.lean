module

public import Gas.Model

/-!
# Arcs between successive visits to a set of names
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace Dilute

variable {L N k : ℕ}

variable {α : Type} {π σ : Equiv.Perm α} {S : Set α} {x y z : α}

def Arc (π : Equiv.Perm α) (S : Set α) (x y : α) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (π^n) x = y ∧ ∀ d : ℕ, 0 < d → d < n → (π^d) x ∉ S

theorem arc_exists [Finite α] (π : Equiv.Perm α) (hx : x ∈ S) :
    ∃ y ∈ S, Arc π S x y := by
  have h : ∃ n : ℕ, 0 < n ∧ (π^n) x ∈ S :=
    ⟨orderOf π,orderOf_pos _,by rwa [pow_orderOf_eq_one,Equiv.Perm.one_apply]⟩
  obtain ⟨hn,hs⟩ := Nat.find_spec h
  exact ⟨_,hs,Nat.find h,hn,rfl,fun d hd ht hm => Nat.find_min h ht ⟨hd,hm⟩⟩

theorem Arc.target (h : Arc π S x y) (g : Arc π S x z) (hy : y ∈ S) (hz : z ∈ S) :
    y = z := by
  obtain ⟨n,hn,rfl,h⟩ := h
  obtain ⟨m,hm,rfl,g⟩ := g
  rcases lt_trichotomy n m with hl|rfl|hl
  · exact (g n hn hl hy).elim
  · rfl
  exact (h m hm hl hz).elim

theorem Arc.source (h : Arc π S x z) (g : Arc π S y z) (hx : x ∈ S) (hy : y ∈ S) :
    x = y := by
  obtain ⟨n,hn,rfl,h⟩ := h
  obtain ⟨m,hm,he,g⟩ := g
  rcases lt_trichotomy n m with hl|rfl|hl
  · rw [show m=n+(m-n) by omega,pow_add,Equiv.Perm.mul_apply] at he
    exact (g (m-n) (by omega) (by omega) (by rwa [(π^n).injective he])).elim
  · exact (π^n).injective he.symm
  rw [show n=m+(n-m) by omega,pow_add,Equiv.Perm.mul_apply] at he
  exact (h (n-m) (by omega) (by omega) (by rwa [(π^m).injective he.symm])).elim

theorem Arc.rewire (h : Arc π S (σ x) y) (hs : ∀ u ∉ S, σ u = u) :
    Arc (π*σ) S x y := by
  obtain ⟨n,hn,he,h⟩ := h
  have ht (d : ℕ) (hd : 0 < d) (hl : d ≤ n) : ((π*σ)^d) x = (π^d) (σ x) := by
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_zero_or_pos d with rfl|h'
      · simp
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply,ih h' (by omega),hs _ (h _ h' hl)]
  exact ⟨n,hn,(ht n hn le_rfl).trans he,fun d hd hl => by rw [ht d hd hl.le];exact h d hd hl⟩

theorem arc_of_same [Fintype α] (h : π.SameCycle x y) : Arc π {x,y} x y := by
  obtain ⟨t,ht,_,he⟩ := Equiv.Perm.SameCycle.exists_pow_eq π h
  have g : ∃ n : ℕ, 0 < n ∧ (π^n) x = y := ⟨t,ht,he⟩
  obtain ⟨hn,hx⟩ := Nat.find_spec g
  refine ⟨_,hn,hx,?_⟩
  intro d hd hl ha
  rcases Set.mem_insert_iff.mp ha with h'|h'
  · apply Nat.find_min g (show Nat.find g - d < Nat.find g by omega)
    refine ⟨by omega,?_⟩
    refine Eq.trans ?_ hx
    conv_rhs => rw [show Nat.find g = Nat.find g - d + d by omega,pow_add,
      Equiv.Perm.mul_apply,h']
  exact Nat.find_min g hl ⟨hd,h'⟩

theorem split_cycle [Fintype α] [DecidableEq α] (h : π.SameCycle x y) (hne : x ≠ y) :
    ¬(π * Equiv.swap x y).SameCycle x y := by
  intro h'
  have hx : Arc π {x,y} (Equiv.swap x y x) x := by
    rw [Equiv.swap_apply_left,Set.pair_comm]
    exact arc_of_same h.symm
  exact hne ((hx.rewire (fun u hu => by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu
    exact Equiv.swap_apply_of_ne_of_ne hu.1 hu.2)).target (arc_of_same h') (by simp) (by simp))

end Dilute
