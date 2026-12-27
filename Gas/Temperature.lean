module

public import Gas.UniformScale

/-!
# Absolute temperature and the zero-temperature permutation law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M k : ℕ} {g β h D R ε : ℝ}

/-- At T = 0 take the fixed-volume limit of the normalized microscopic law. -/
def lawAt (L N : ℕ) (g T : ℝ) : Perm N → ℝ :=
  if T = 0 then limUnder atTop (fun β => law L N g β) else law L N g T⁻¹

theorem at_zero (L N : ℕ) (hg : 0 ≤ g) :
    Tendsto (fun β => law L N g β) atTop (𝓝 (equally N)) ∧ lawAt L N g 0 = equally N := by
  have h : Tendsto (fun β => law L N g β) atTop (𝓝 (equally N)) := by
    apply tendsto_pi_nhds.mpr
    intro π
    have hh := (Winter.frozen L N hg).mul_const 2
    rw [zero_mul] at hh
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun β => ?_) hh
    rw [Real.dist_eq,tv,div_mul_cancel₀ _ (by norm_num)]
    exact single_le_sum (f:=fun σ => |law L N g β σ - equally N σ|) (fun _ _ => abs_nonneg _) (mem_univ π)
  exact ⟨h,by rw [lawAt,ite_eq_left rfl,h.limUnder_eq]⟩

theorem equally_nn (π : Perm N) : 0 ≤ equally N π := (inv_pos.mpr (order_pos _)).le

theorem equally_sum (N : ℕ) : ∑ π, equally N π = 1 := by
  unfold equally
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (order_pos _).ne'

theorem equally_delete (e : Fin k ↪ Fin N) :
    tv (deletedLaw (equally N) e) (equally k) = 0 := by
  obtain ⟨c,_,h⟩ := tagged_mix k
  apply le_antisymm _ (tv_nn _ _)
  rw [← mul_zero c]
  exact h le_rfl (equally_sum _) (fun _ => by simp [equally]) e

variable {T : ℝ}

theorem lawAt_probability (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ T) :
    (∀ π, 0 ≤ lawAt L N g T π) ∧ (∑ π, lawAt L N g T π) = 1 ∧
      Central (lawAt L N g T) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,(at_zero L N hg).2]
    exact ⟨equally_nn,equally_sum _,by intro _ _ _;rfl⟩
  rw [lawAt,ite_eq_right h.ne']
  refine ⟨law_nn hg (inv_pos.mpr h).le,law_sum _ _ _ _,?_⟩
  intro π σ hc
  exact congrArg (· / totalMass _ _ _ T⁻¹) (mass_central _ _ hg (inv_pos.mpr h) hc)

end Dilute
