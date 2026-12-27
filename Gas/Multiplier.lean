module

public import Gas.Projector

/-!
# Tag multipliers preserve the bath depletion bound
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem field_mass (v : Config L N → ℝ) : BH.mass v = v ⬝ᵥ v := by
  simp only [BH.mass,sq,dotProduct]

theorem field_nn (v : Config L N → ℝ) : 0 ≤ BH.mass v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem projector_mass {P : Raw L N} (pt : Pᵀ = P) (pp : P*P=P) (v : Config L N → ℝ) :
    BH.mass (P *ᵥ v) = v ⬝ᵥ P *ᵥ v := by
  rw [field_mass,dotProduct_mulVec,← mulVec_transpose,pt,mulVec_mulVec,pp,dotProduct_comm]

theorem slotFlat_mul (L : ℕ) (i : Fin N) :
    slot i (flat L) * slot i (flat L) = slot i (flat L) := by
  have hh : flat L * flat L = flat L := by
    ext X Y
    rw [Matrix.mul_apply]
    simp only [flat,of_apply,sum_const,card_univ,nsmul_eq_mul,
      show (Fintype.card (Site L):ℝ) = volume L by rfl]
    have := volume_pos L
    field_simp
  rw [slot,tens_mul]
  congr 1
  funext j
  split_ifs <;> simp only [hh,Matrix.one_mul]

theorem slotFlat_tr (L : ℕ) (i : Fin N) :
    (slot i (flat L))ᵀ = slot i (flat L) := slot_transpose _ _

theorem excited_mass (i : Fin N) (v : Config L N → ℝ) :
    v ⬝ᵥ excited L i *ᵥ v = BH.mass (excited L i *ᵥ v) := by
  apply Eq.symm
  apply projector_mass
  · rw [excited,transpose_sub,transpose_one,slotFlat_tr]
  simp only [excited,Matrix.mul_sub,Matrix.sub_mul,slotFlat_mul,Matrix.one_mul,
    Matrix.mul_one,sub_self,sub_zero]

theorem excited_le (i : Fin N) (v : Config L N → ℝ) :
    v ⬝ᵥ excited L i *ᵥ v ≤ BH.mass v := by
  rw [excited,sub_mulVec,one_mulVec,dotProduct_sub,← field_mass,
    ← projector_mass (slotFlat_tr L i) (slotFlat_mul L i)]
  exact sub_le_self _ (field_nn _)

variable (e : Slots N k)

def mark (f : Config L k → ℝ) : Raw L N := diagonal (fun X => f (tags e X))

theorem mark_tr (f : Config L k → ℝ) : (mark e f)ᵀ = mark e f := diagonal_transpose _

theorem mark_apply (f : Config L k → ℝ) (v : Config L N → ℝ) (X : Config L N) :
    (mark e f *ᵥ v) X = f (tags e X) * v X := mulVec_diagonal _ _ _

theorem mark_one (L : ℕ) : mark e (fun _ : Config L k => 1) = 1 := diagonal_one

variable {f : Config L k → ℝ} {C : ℝ}

theorem mark_mass (hf : ∀ U, |f U| ≤ C) (v : Config L N → ℝ) :
    BH.mass (mark e f *ᵥ v) ≤ C^2 * BH.mass v := by
  simp only [BH.mass,mark_apply,mul_pow,mul_sum]
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((hf _).trans (le_abs_self _))) (sq_nonneg _)

theorem mark_rest (i : Fin (N-k)) (v : Config L N → ℝ) :
    excited L (e (.inr i)) *ᵥ mark e f *ᵥ v =
      mark e f *ᵥ excited L (e (.inr i)) *ᵥ v := by
  have ht (X : Config L N) (x : Site L) :
      tags e (Function.update X (e (.inr i)) x) = tags e X := by
    funext j
    simp [tags]
  funext X
  simp only [excited,sub_mulVec,one_mulVec,Pi.sub_apply,mark_apply,slot_apply,ht,mul_sub,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem mark_defects (hf : ∀ U, |f U| ≤ C) (v : Config L N → ℝ) :
    defects (mark e f *ᵥ v) ≤ C^2 * (defects v + k*BH.mass v) := by
  unfold defects
  rw [sum_slots e,sum_slots e (fun i => v ⬝ᵥ excited L i *ᵥ v)]
  have ht := sum_nonneg (s := univ) (fun i _ =>
    show 0 ≤ v ⬝ᵥ excited L (e (.inl i)) *ᵥ v by rw [excited_mass];exact field_nn _)
  have ha := sum_le_sum (s := univ) fun i _ =>
    (excited_le (e (.inl i)) (mark e f *ᵥ v)).trans (mark_mass e hf v)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at ha
  have hb := sum_le_sum (s := univ) fun i _ =>
    show (mark e f *ᵥ v) ⬝ᵥ excited L (e (.inr i)) *ᵥ mark e f *ᵥ v ≤
        C^2 * (v ⬝ᵥ excited L (e (.inr i)) *ᵥ v) by
      rw [excited_mass,excited_mass,mark_rest]
      exact mark_mass e hf _
  rw [← mul_sum] at hb
  linarith only [ha,hb,mul_nonneg (sq_nonneg C) ht]

end Dilute
