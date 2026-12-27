module

public import Gas.Condensed

/-!
# Prescribed closed cycles in the named law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ} (e : Slots N k) (σ : Perm k)

def prescribed (π : Perm N) : Prop :=
  ∀ i, π (e (.inl i)) = e (.inl (σ i))

theorem joined_left (τ : Perm (N-k)) (i : Fin k) :
    joined e σ τ (e (.inl i)) = e (.inl (σ i)) := by simp [joined]

theorem joined_right (τ : Perm (N-k)) (i : Fin (N-k)) :
    joined e σ τ (e (.inr i)) = e (.inr (τ i)) := by simp [joined]

theorem extension_unique : Function.Injective (joined e σ) := by
  intro τ υ h
  apply Equiv.ext
  intro i
  have t := congrArg (fun π : Perm N => π (e (.inr i))) h
  simpa only [joined_right,Equiv.apply_eq_iff_eq,Sum.inr.injEq] using t

theorem extension_exists (π : Perm N) (h : prescribed e σ π) :
    ∃ τ, joined e σ τ = π := by
  have hr (i : Fin (N-k)) : ∃ j, π (e (.inr i)) = e (.inr j) := by
    obtain ⟨a,ha⟩ := e.surjective (π (e (.inr i)))
    cases a with
    | inr j => exact ⟨j,ha.symm⟩
    | inl j =>
      obtain ⟨u,rfl⟩ := σ.surjective j
      exact False.elim (Sum.inl_ne_inr (e.injective (π.injective ((h u).trans ha))))
  choose f hf using hr
  have hi : Function.Injective f := by
    intro i j hij
    exact Sum.inr.inj (e.injective (π.injective ((hf i).trans (by rw [hij,hf]))))
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨τ,?_⟩
  apply Equiv.ext
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => exact (joined_left e σ τ i).trans (h i).symm
  | inr i => exact (joined_right e σ τ i).trans (hf i).symm

def twist (A : Raw L N) := ∑ X, A X (X ∘ joined e σ 1)

theorem twist_sum (L : ℕ) (g β : ℝ) :
    ∑ τ, mass L g β (joined e σ τ) = order (N-k) * twist e σ (tagT L e g β) := by
  simp only [mass_eq,twist,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  have hh (τ : Perm (N-k)) :
      (X ∘ joined e σ 1) ∘ joined e 1 τ = X ∘ joined e σ τ := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp [joined_left,joined_right]
  conv_lhs => arg 2; ext τ; rw [← hh τ]
  rw [bath_sum e (paths L N g β X)]
  congr 1
  rw [tagT,Matrix.mul_apply]
  unfold mulVec dotProduct
  apply sum_congr rfl
  intro Y _
  rw [mul_comm,← bath_tr e L,transpose_apply,bath_tr]

theorem specified_trace (L : ℕ) (g β : ℝ) :
    (order N / order (N-k)) *
      (∑ π : Perm N, if prescribed e σ π then law L N g β π else 0) =
      twist e σ (tagT L e g β) / sectorZ L N g β := by
  rw [← sum_filter]
  have hs : univ.filter (prescribed e σ) = univ.image (joined e σ) := by
    ext π
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨extension_exists e σ π,by rintro ⟨τ,rfl⟩; exact joined_left e σ τ⟩
  rw [hs,sum_image (extension_unique e σ).injOn]
  simp only [law,← sum_div,norm_eq,twist_sum]
  have := order_pos N
  have := order_pos (N-k)
  have := sector_pos L N g β
  field_simp

end Dilute
