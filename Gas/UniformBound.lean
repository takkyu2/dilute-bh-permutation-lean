module

public import Gas.Expense

/-!
# Finite marginal tests for comparison with uniform permutations
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def equally (N : ℕ) : Perm N → ℝ := fun _ => (order N)⁻¹

def uniformSpread (N : ℕ) (F : Shape → ℝ) := E N (fun M => |F M - 1|)

def separated (N : ℕ) (F : Shape → ℝ) (S : Finset (Counts k)) :=
  ∑ m ∈ S, |countMass N F m - countMass N (fun _ => 1) m|

theorem Central.uniformSpread {p : Perm N → ℝ} (hp : Central p) :
    Dilute.uniformSpread N (density p) = 2 * tv p (equally N) := by
  have h : Central (equally N) := fun _ _ _ => rfl
  rw [← hp.distance h]
  refine E_congr fun M hm => ?_
  obtain ⟨π,rfl⟩ := representative hm
  rw [h.evaluate,equally,mul_inv_cancel₀ (order_pos _).ne']

theorem constant_smooth {A δ : ℝ} (ha : 1 ≤ A) (hd : 0 ≤ δ) (N : ℕ) :
    Smooth N (fun _ => 1) (fun _ => 0) A δ where
  one := ha
  nn _ := zero_le_one
  bad _ := le_rfl
  norm := E_const _ _
  small := (E_const _ _).le.trans hd
  join _ := by simpa
  slope _ _ := by have : 0 ≤ A := zero_le_one.trans ha; simp;positivity

theorem separated_le (N : ℕ) (F : Shape → ℝ) (S : Finset (Counts k)) :
    separated N F S ≤ uniformSpread N F := by
  simp only [separated,countMass_point,← E_sub]
  refine (sum_le_sum fun _ _ => E_abs _ _).trans ?_
  rw [← E_sum]
  refine E_mono fun M _ => ?_
  have ht (m : Counts k) : |(if counts k M = m then F M else 0) -
      (if counts k M = m then 1 else 0)| = if counts k M = m then |F M - 1| else 0 := by
    split <;> simp
  simp only [ht,sum_ite_eq]
  split
  · exact le_rfl
  exact abs_nonneg _

theorem short_separated {F : Shape → ℝ} (hF : ∀ M, 0 ≤ F M)
    (S : Finset (Counts k)) (q p : Counts k → ℝ) :
    ShortBound N k F (fun _ => 1) (costShort N F S q + costShort N (fun _ => 1) S p +
      ∑ m ∈ S, |q m - p m|) := by
  intro f hf
  simp only [mul_sub,E_sub]
  have h := costShort_bound (N := N) hF S q f hf
  have h' := costShort_bound (N := N) (fun _ => zero_le_one) S p f hf
  have hd : (∑ m ∈ S, f (bag m)*q m) - (∑ m ∈ S, f (bag m)*p m) ≤
      ∑ m ∈ S, |q m - p m| := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun m _ => ?_
    rw [← mul_sub]
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (hf _))
  linarith only [(abs_le.mp h).2,(abs_le.mp h').1,hd]

end Dilute
