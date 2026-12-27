module

public import Gas.Selection

/-!
# Compressing a trace to the fully symmetric sector
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem sym_gen (L N : ℕ) (g : ℝ) : pathGen L N g * sym L N = sym L N * pathGen L N g := by
  let R : SqR (Fock L N) := extH N g (0 : Landscape L)
  have hr : Rᵀ = R := ext_symm _ _ _
  have h : pathGen L N g * B L N = B L N * R := external_acts N g _
  have ht := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,pathGen_symm,hr] at ht
  rw [sym,← Matrix.mul_assoc,h,Matrix.mul_assoc,← ht,Matrix.mul_assoc]

theorem sym_heat (L N : ℕ) (g β : ℝ) :
    paths L N g β * sym L N = sym L N * paths L N g β :=
  evolution_intertwine (pathGen_symm _ _ _) (pathGen_symm _ _ _) _ (sym_gen L N g) β

variable (e : Slots N k) (g β : ℝ)

theorem sym_bath (L : ℕ) : sym L N * bath L e = sym L N := by
  rw [sym,Matrix.mul_assoc,B_bath]

theorem sym_T (L : ℕ) : tagT L e g β * sym L N = sym L N * tagT L e g β := by
  rw [tagT,Matrix.mul_assoc,bath_sym,← Matrix.mul_assoc,← sym_heat,Matrix.mul_assoc,sym_bath]

theorem ipT_right_sym (A B : Raw L N) :
    ipT e g β (A * sym L N) B = ipT e g β A (B * sym L N) := by
  rw [ipT,ipT,aveT,aveT,transpose_mul,sym_tr,← Matrix.mul_assoc,← Matrix.mul_assoc,sym_T,
    Matrix.mul_assoc (sym L N),Matrix.mul_assoc (sym L N),trace_mul_comm (sym L N)]
  simp only [Matrix.mul_assoc]

theorem ipT_restrict (A : Raw L N) :
    ipT e g β (A * sym L N) (A * sym L N) ≤ ipT e g β A A := by
  have h := ipT_nn e g β (A - A * sym L N)
  rw [ipT_sub,ipT_sym,ipT_sub,ipT_sym e g β (A - A * sym L N) (A * sym L N),ipT_sub,
    ipT_right_sym e g β A (A * sym L N),Matrix.mul_assoc,sym_mul] at h
  rw [ipT_right_sym,Matrix.mul_assoc,sym_mul]
  linarith [ipT_sym e g β (A * sym L N) A]

theorem mark_bath (f : Config L k → ℝ) :
    mark e f * bath L e = bath L e * mark e f := by
  ext X Y
  rw [mark,diagonal_mul,mul_diagonal,bath,box_apply,Matrix.one_apply]
  split_ifs with h
  · rw [h,mul_comm]
  simp

theorem mark_supported (f : Config L k → ℝ) :
    bath L e * (mark e f * sym L N) = mark e f * sym L N := by
  rw [← Matrix.mul_assoc,← mark_bath,Matrix.mul_assoc,bath_sym]

theorem mark_square {C : ℝ} {f : Config L k → ℝ} (hf : ∀ U, f U^2 ≤ C) (A : Raw L N) :
    ipT e g β (mark e f * A) (mark e f * A) ≤ C * ipT e g β A A := by
  simp only [ipT_sq,BH.mass,← mulVec_mulVec,mark_apply,mul_pow,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)) (sector_pos _ _ _ _).le

theorem ipT_project {Q : Raw L N} (ht : Qᵀ = Q) (hq : Q * Q = Q) (A : Raw L N) :
    ipT e g β (Q*A) (Q*A) ≤ ipT e g β A A := by
  have h := ipT_nn e g β (A-Q*A)
  rw [ipT_sub,ipT_sym,ipT_sub,ipT_sym e g β (A-Q*A) (Q*A),ipT_sub] at h
  have hq' (X : Raw L N) : Q * (Q * X) = Q * X := by rw [← Matrix.mul_assoc,hq]
  simp only [ipT,transpose_mul,ht,Matrix.mul_assoc,hq'] at h ⊢
  linarith

end Dilute
