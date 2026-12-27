module

public import Gas.Basis

/-!
# The two projections in the position representation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k)

def tagFlat (L : ℕ) (e : Slots N k) : Raw L N := box e (liftAll k (flat L)) 1

theorem tagFlat_tr (L : ℕ) : (tagFlat L e)ᵀ = tagFlat L e := by
  rw [tagFlat,box_transpose,lift_transpose,transpose_one]
  rfl

theorem flat_entry (X Y : Config L k) : liftAll k (flat L) X Y = (volume L^k)⁻¹ := by
  simp [liftAll,tens,flat]

theorem tagFlat_action (v : Config L N → ℝ) (X : Config L N) :
    (tagFlat L e *ᵥ v) X =
      (∑ U, v (assemble L e (U,rest e X))) / volume L^k := by
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [tagFlat,box_left,rest_asm,mulVec,dotProduct]
  simp only [flat_entry,← mul_sum,div_eq_inv_mul]

theorem tagFlat_mul (L : ℕ) : tagFlat L e * tagFlat L e = tagFlat L e := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  funext X
  simp only [tagFlat_action,rest_asm,sum_const,card_univ,nsmul_eq_mul,card_config]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (volume_pos L).ne')]

theorem sym_coeff (v : Config L N → ℝ) :
    coeff (sym L N *ᵥ v) = sym L N *ᵥ coeff v := by
  funext X
  apply mul_left_cancel₀ (order_pos N).ne'
  simp only [sym,← mulVec_mulVec,← project_sum,coeff,lift_transpose,perm_lift]
  rw [mulVec,dotProduct,mul_sum]
  conv_rhs => arg 2; ext σ; rw [mulVec,dotProduct]
  rw [sum_comm (s := (univ : Finset (Perm N)))]
  apply sum_congr rfl
  intro Y _
  rw [← mul_sum,mul_left_comm,project_sum]

theorem lift_box (A : Orb L) :
    liftAll N A = box e (liftAll k A) (liftAll (N-k) A) :=
  Matrix.ext (lift_split e A)

theorem tagFlat_diag (L : ℕ) :
    (liftAll N (frame0 L))ᵀ * tagFlat L e * liftAll N (frame0 L) =
      box e (liftAll k (diagonal dz)) 1 := by
  rw [lift_box e,box_transpose,tagFlat,box_mul,box_mul,Matrix.mul_one,
    lift_ortho _ (frame0_iso L),liftAll,liftAll,tens_transpose,tens_mul,tens_mul]
  simp only [frame0_diag,liftAll]

theorem tagFlat_coeff (v : Config L N → ℝ) :
    coeff (tagFlat L e *ᵥ v) = selectZero e (coeff v) := by
  have hv : liftAll N (frame0 L) *ᵥ coeff v = v := by
    rw [coeff,mulVec_mulVec,mul_eq_one_comm.mp (lift_ortho N (frame0_iso L)),one_mulVec]
  conv_lhs => rw [← hv]
  unfold coeff
  rw [mulVec_mulVec,mulVec_mulVec,tagFlat_diag]
  funext X
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [box_left,selectZero,tags_asm,mulVec,dotProduct]
  have he (W : Config L k) : liftAll k (diagonal dz) U W =
      if U = W then (if U = 0 then 1 else 0) else 0 := by
    simp [liftAll,tens,diagonal_apply,prod_ite_zero,funext_iff,dz]
  simp only [he,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true]

theorem stable.coeff_stable {v : Config L N → ℝ} (hv : stable e v) : stable e (coeff v) := by
  intro τ X
  rw [coeff,lift_transpose,perm_lift]
  simp only [hv τ]

theorem mass_coeff (v : Config L N → ℝ) : BH.mass (coeff v) = BH.mass v := by
  exact sum_sq_isometry (liftAll N (frame0 L))ᵀ (by
    rw [transpose_transpose]; exact mul_eq_one_comm.mp (lift_ortho N (frame0_iso L))) v

theorem projector_gap (v : Config L N → ℝ) (hv : stable e v) :
    N * BH.mass ((sym L N - tagFlat L e) *ᵥ v) ≤ k * defects v := by
  rw [← mass_coeff,coeff_defects,sub_mulVec,
      show coeff (sym L N *ᵥ v - tagFlat L e *ᵥ v) =
        coeff (sym L N *ᵥ v) - coeff (tagFlat L e *ᵥ v) from mulVec_sub _ _ _,
      sym_coeff,tagFlat_coeff]
  exact orbit_projection e _ (hv.coeff_stable e)

end Dilute
