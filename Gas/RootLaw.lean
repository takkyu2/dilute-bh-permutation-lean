module

public import Gas.RootTags

/-!
# Exact swap symmetry on separately returning tags
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type} [Fintype α] [DecidableEq α]
variable {π σ : Equiv.Perm α} {S K : Finset α} {i j z : α}

variable [Fintype γ] [DecidableEq γ]
variable {w : Equiv.Perm α → ℝ} {e d : γ ↪ α}

def RootSym (S : Finset α) (w : Equiv.Perm α → ℝ) :=
  ∀ i ∉ S, ∀ j ∉ S, ∀ π, w (π * Equiv.swap i j) = w π

def diff (e : γ ↪ α) (ρ : Equiv.Perm γ) (i j : γ) (π : Equiv.Perm α) :=
  flag (Induces e π (ρ * Equiv.swap i j)) - flag (Induces e π ρ)

omit [DecidableEq α] [DecidableEq γ] in
theorem arrivals (e : γ ↪ α) (π : Equiv.Perm α) (S : Finset α) :
    ∑ d : γ ↪ α, flag (Arrives e d π S) = flag (Distinct e π S) := by
  by_cases h : Distinct e π S
  · obtain ⟨d,hd⟩ := h.routes
    rw [sum_eq_single_of_mem d (mem_univ _) (fun d' _ hh => by
      have hn : ¬Arrives e d' π S := fun he => hh (he.unique hd)
      simp [flag,hn])]
    simp [flag,hd,h]
  rw [sum_eq_zero]
  · simp [flag,h]
  exact fun d _ => by simp [flag,show ¬Arrives e d π S from fun he => h he.distinct]

omit [Fintype γ] in
theorem RootSym.same (a : RootSym S w) (hi : ∀ i, e i ∈ S) (d : γ ↪ α)
    (ρ : Equiv.Perm γ) (i j : γ) :
    ∑ π, w π * flag (Arrives e d π S) * flag (Induces e π ρ) =
      ∑ π, w π * flag (Arrives e d π S) * flag (Induces e π (ρ * Equiv.swap i j)) := by
  by_cases h : ∀ k, d k ∉ S
  · let σ := Equiv.swap (d i) (d j)
    have hs (x) (hx : x ∈ S) : σ x = x := Equiv.swap_apply_of_ne_of_ne
      (fun he => h i (he ▸ hx)) (fun he => h j (he ▸ hx))
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have he : Arrives e d (π*σ) S ↔ Arrives e d π S := by
      unfold Arrives
      exact forall_congr' fun k => by rw [dest_rewire (hi k) hs]
    simp only [Equiv.coe_mulRight,he,show w (π*σ) = w π from a _ (h i) _ (h j) _]
    by_cases hv : Arrives e d π S
    · have hh : Induces e (π*σ) (ρ*Equiv.swap i j) ↔ Induces e π ρ := by
        refine ⟨fun hp => ?_,fun hp => hv.swap hi hp i j⟩
        simpa only [σ,mul_assoc,Equiv.swap_mul_self,mul_one] using (he.mpr hv).swap hi hp i j
      rw [hh]
    simp [flag,hv]
  have hn (π) : ¬Arrives e d π S := fun hd => h hd.out
  simp [flag,hn]

theorem RootSym.success (a : RootSym S w) (hi : ∀ i, e i ∈ S)
    (ρ : Equiv.Perm γ) (i j : γ) :
    ∑ π, w π * flag (Distinct e π S) * diff e ρ i j π = 0 := by
  simp_rw [← arrivals,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro d _
  simp only [diff,mul_sub,sum_sub_distrib,a.same hi d ρ i j,sub_self]

theorem RootSym.bias (a : RootSym S w) (hn : ∀ π, 0 ≤ w π) (hi : ∀ i, e i ∈ S)
    (ρ : Equiv.Perm γ) (i j : γ) :
    |∑ π, w π * diff e ρ i j π| ≤ ∑ π, w π * flag (¬Distinct e π S) := by
  conv_lhs => arg 1; rw [← sub_zero (∑ π, _),← a.success hi ρ i j,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro π _
  by_cases h : Distinct e π S
  · simp [flag,h]
  have he : |diff e ρ i j π| ≤ 1 := by
    unfold diff flag
    split_ifs <;> norm_num
  simpa [flag,h,abs_mul,abs_of_nonneg (hn π)] using mul_le_mul_of_nonneg_left he (hn π)

end Dilute.Route
