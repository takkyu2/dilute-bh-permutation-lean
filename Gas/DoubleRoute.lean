module

public import Gas.RootLaw

/-!
# Reading an alternating permutation on its second face
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type}
variable {σ τ : Equiv.Perm α} {i j : α}
open Sum

def double (σ τ : Equiv.Perm α) : Equiv.Perm (α ⊕ α) where
  toFun := Sum.elim (inr ∘ σ) (inl ∘ τ)
  invFun := Sum.elim (inr ∘ τ.symm) (inl ∘ σ.symm)
  left_inv := by rintro (i|j) <;> simp
  right_inv := by rintro (i|j) <;> simp

@[simp] theorem onA (σ τ : Equiv.Perm α) (i : α) : double σ τ (inl i) = inr (σ i) := rfl
@[simp] theorem onB (σ τ : Equiv.Perm α) (i : α) : double σ τ (inr i) = inl (τ i) := rfl

def atB (e : γ ↪ α) : γ ↪ (α ⊕ α) where
  toFun := inr ∘ e
  inj' := fun _ _ h => e.injective (Sum.inr.inj h)

@[simp] theorem atB_apply (e : γ ↪ α) (i : γ) : atB e i = inr (e i) := rfl

theorem even_step (σ τ : Equiv.Perm α) (n : ℕ) (i : α) :
    (double σ τ ^ (2*n)) (inr i) = inr (((σ*τ)^n) i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,pow_add,Equiv.Perm.mul_apply,ih,sq,
      Equiv.Perm.mul_apply,onB,onA,pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]

theorem odd_step (σ τ : Equiv.Perm α) (n : ℕ) (i : α) :
    (double σ τ ^ (2*n+1)) (inr i) = inl (τ (((σ*τ)^n) i)) := by
  rw [pow_succ',Equiv.Perm.mul_apply,even_step,onB]

theorem odd_target (σ τ : Equiv.Perm α) (n : ℕ) (i : α) :
    σ (τ (((σ*τ)^n) i)) = ((σ*τ)^(n+1)) i := by rw [pow_succ'];rfl

theorem double_arc (e : γ ↪ α) :
    Arc (double σ τ) (Set.range (atB e)) (inr i) (inr j) ↔ Arc (σ*τ) (Set.range e) i j := by
  constructor
  · rintro ⟨n,hn,he,ha⟩
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
    · rw [h,even_step] at he
      refine ⟨n/2,by omega,Sum.inr.inj he,?_⟩
      rintro t ht hl ⟨k,hk⟩
      exact ha (2*t) (by omega) (by omega) ⟨k,by rw [atB_apply,even_step,hk]⟩
    rw [h,odd_step] at he
    contradiction
  rintro ⟨n,hn,he,ha⟩
  refine ⟨2*n,by omega,by rw [even_step,he],?_⟩
  rintro t ht hl ⟨k,hk⟩
  rw [atB_apply] at hk
  rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with h|h
  · rw [h,even_step] at hk
    exact ha (t/2) (by omega) (by omega) ⟨k,Sum.inr.inj hk⟩
  rw [h,odd_step] at hk
  contradiction

theorem double_induces (e : γ ↪ α) (ρ : Equiv.Perm γ) :
    Induces (atB e) (double σ τ) ρ ↔ Induces e (σ*τ) ρ :=
  forall_congr' fun _ => double_arc e

variable {R : Finset (α ⊕ α)} {S : Finset α}

structure Face (σ : Equiv.Perm α) (S : Finset α) (R : Finset (α ⊕ α)) : Prop where
  left : ∀ i, inl i ∈ R ↔ σ i ∈ S
  right : ∀ i, inr i ∈ R

theorem Face.hit (a : Face σ S R) :
    Hit (double σ τ) R (inr i) (inl j) ↔ Hit (σ*τ) S i (σ j) := by
  constructor
  · rintro ⟨hz,n,hn,he,ha⟩
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
    · rw [h,even_step] at he
      contradiction
    rw [h,odd_step] at he
    refine ⟨mt (a.left _).mpr hz,n/2+1,by omega,?_,?_⟩
    · rw [← odd_target,Sum.inl.inj he]
    intro t ht hl
    have hh := ha (2*(t-1)+1) (by omega) (by omega)
    simp only [odd_step,Set.mem_compl_iff,mem_coe,a.left,odd_target,Nat.sub_add_cancel ht] at hh
    exact hh
  rintro ⟨hz,n,hn,he,ha⟩
  refine ⟨mt (a.left _).mp hz,2*(n-1)+1,by omega,?_,?_⟩
  · rw [odd_step]
    exact congrArg inl (σ.injective (by rw [odd_target,Nat.sub_add_cancel hn,he]))
  intro t ht hl
  simp only [Set.mem_compl_iff,mem_coe,not_not]
  rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with h|h
  · rw [h,even_step];exact a.right _
  rw [h,odd_step,a.left,odd_target]
  exact not_not.mp (ha _ (by omega) (by omega))

end Dilute.Route
