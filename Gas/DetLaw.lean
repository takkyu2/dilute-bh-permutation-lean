module

public import Gas.DetTilt

/-!
# The probability determinant and a finite test identity
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

variable {c : α → V} {D : Finset α} {w : Equiv.Perm α → ℝ}

omit [Fintype V] in
theorem Symmetry.base (a : Symmetry c D w) :
    ∑ π, w π * (killed c D π 1).det = ∑ π, w π * flag (missed π D = ∅) := by
  have he := a.weighted (fun _ => 1)
  simp only [mul_one] at he
  simp only [killed_det,Pi.one_apply,prod_const_one,one_mul]
  rw [he]
  apply sum_congr rfl
  intro π _
  have h : Closed π ∅ := by simp [Closed]
  rw [← det_exact h (empty_subset D),sdiff_empty]

omit [Fintype V] in
theorem base_nn (c : α → V) (D : Finset α) (π : Equiv.Perm α) : 0 ≤ (killed c D π 1).det := by
  let w (σ : Equiv.Perm α) := flag (averageRow c D σ = averageRow c D π)
  have h : Symmetry c D w := by
    intro i hi j hj he σ
    have hs : averageRow c D (σ * Equiv.swap i j) = averageRow c D σ :=
      funext (average_swap c hi hj he σ)
    simp [w,hs]
  have hp : 0 < ∑ σ, w σ := sum_pos' (fun _ _ => flag_nn _)
    ⟨π,mem_univ _,by simp [w,flag]⟩
  apply nonneg_of_mul_nonneg_right _ hp
  rw [sum_mul]
  have he (σ : Equiv.Perm α) : w σ * (killed c D π 1).det = w σ * (killed c D σ 1).det := by
    unfold w flag
    split
    next hs => simp only [killed,hs]
    simp
  simp_rw [he]
  rw [h.base]
  exact sum_nonneg fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)

omit [Fintype V] [Fintype α] [DecidableEq V] in
theorem Symmetry.restrict (a : Symmetry c S w) (K : Finset α) :
    Symmetry c (S \ K) (fun π => w π * flag (Closed π K)) := by
  intro i hi j hj he π
  obtain ⟨hi,h1⟩ := mem_sdiff.mp hi
  obtain ⟨hj,h2⟩ := mem_sdiff.mp hj
  have hg (k : α) : Equiv.swap i j k ∈ K ↔ k ∈ K := by
    by_cases h : k = i
    · simp [h,h1,h2]
    by_cases h' : k = j
    · simp [h',h1,h2]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have hh : Closed (π * Equiv.swap i j) K ↔ Closed π K := by
    refine ⟨fun g k => ?_, fun g k => (g _).trans (hg k)⟩
    simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_self,hg] using g (Equiv.swap i j k)
  simp only [a _ hi _ hj he,hh]

omit [Fintype V] in
theorem Symmetry.missed_law (a : Symmetry c S w) (hk : K ⊆ S) :
    ∑ π, w π * flag (Closed π K) * (killed c (S \ K) π 1).det =
      ∑ π, w π * flag (missed π S = K) := by
  have he := (a.restrict K).weighted (fun _ => 1)
  simp only [mul_one] at he
  simp only [killed_det,Pi.one_apply,prod_const_one,one_mul]
  rw [he]
  apply sum_congr rfl
  intro π _
  by_cases hc : Closed π K
  · rw [det_exact hc hk];simp [flag,hc]
  have hn : missed π S ≠ K := fun e => hc (e ▸ missed_closed π S)
  simp [flag,hc,hn]

theorem Symmetry.test (a : Symmetry c S w) {f : V → ℕ → ℝ} (hf : Test f) (K : Finset α) :
    ∑ π, w π * contribution π S K (productTest c f) =
      ∑ π, w π * flag (Closed π K) * (productTest c f K *
        (killed c (S \ K) π (ratios c f K)).det) := by
  have he := (a.restrict K).weighted (fun T => productTest c f (K ∪ T))
  simp only [hf.formula (show Disjoint K (S \ K) from disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi)] at he
  simp only [contribution,← mul_assoc (w _) (flag _)]
  exact he.symm

end Dilute.Route
