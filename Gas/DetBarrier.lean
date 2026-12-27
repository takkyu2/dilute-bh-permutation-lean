module

public import Gas.DetTilt

/-!
# A truncated exponential test for the maximum number of missing slots
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def Safe (c : α → V) (J : Finset V) (r : ℝ) (K : Finset α) : Prop :=
  ∀ v ∈ J, ((pool c K v).card:ℝ) < r

def barrier (J : Finset V) (b r : ℝ) (v : V) (n : ℕ) :=
  if v ∈ J then max 0 (1 - Real.exp (b*((n:ℝ)-r))) else 1

variable {b r C : ℝ} {J : Finset V} {c : α → V}

omit [Fintype V] in
theorem barrier_test (J : Finset V) (hb : 0 < b) (r : ℝ) : Test (barrier J b r) := by
  constructor
  · intro v n
    unfold barrier
    split
    · exact le_max_left _ _
    exact zero_le_one
  intro v n
  by_cases h : v ∈ J
  · simp only [barrier,h,ite_true]
    exact max_le_max le_rfl (sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by push_cast;linarith) hb.le)) _)
  simp [barrier,h]

omit [Fintype α] [DecidableEq α] in
theorem barrier_zero (hb : 0 < b) (h : ¬Safe c J r K) :
    productTest c (barrier J b r) K = 0 := by
  unfold Safe at h
  push Not at h
  obtain ⟨v,hv,he⟩ := h
  apply prod_eq_zero (mem_univ v)
  rw [barrier,ite_eq_left hv,max_eq_left]
  exact sub_nonpos.mpr (Real.one_le_exp (mul_nonneg hb.le (sub_nonneg.mpr he)))

omit [Fintype α] [DecidableEq α] in
theorem barrier_empty (c : α → V) (J : Finset V) (hb : 0 < b) (hr : 0 ≤ r) :
    1 - (J.card:ℝ)*Real.exp (-(b*r)) ≤ productTest c (barrier J b r) ∅ := by
  have hp : 0 ≤ 1-Real.exp (-(b*r)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hr)))
  have he : productTest c (barrier J b r) ∅ = (1-Real.exp (-(b*r)))^J.card := by
    simp [productTest,barrier,pool,max_eq_right hp]
  rw [he]
  simpa only [neg_mul,mul_neg,sub_eq_add_neg,add_comm] using
    (one_add_mul_le_pow (show -2 ≤ -Real.exp (-(b*r)) from by linarith) J.card)

end Dilute.Route
