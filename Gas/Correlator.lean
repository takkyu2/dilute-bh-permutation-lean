module

public import Gas.Multiplier

/-!
# Trace pairings normalized by the fully symmetric partition function
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) (g β : ℝ)

def aveT (A : Raw L N) := (tagT L e g β * A).trace / sectorZ L N g β

def ipT (A B : Raw L N) := aveT e g β (Aᵀ * B)

theorem aveT_add (A B : Raw L N) :
    aveT e g β (A+B) = aveT e g β A + aveT e g β B := by
  rw [aveT,Matrix.mul_add,trace_add,add_div];rfl

theorem aveT_sub (A B : Raw L N) :
    aveT e g β (A-B) = aveT e g β A - aveT e g β B := by
  rw [aveT,Matrix.mul_sub,trace_sub,sub_div];rfl

theorem aveT_scale (a : ℝ) (A : Raw L N) :
    aveT e g β (a • A) = a * aveT e g β A := by
  rw [aveT,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc];rfl

theorem aveT_col (A : Raw L N) :
    aveT e g β A = form (tagT L e g (β/2)).col (sectorZ L N g β) A := by
  rw [covar_form,tagT_square];rfl

theorem ipT_sym (A B : Raw L N) : ipT e g β A B = ipT e g β B A := by
  rw [ipT,ipT,aveT,aveT,← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,
    tagT_tr,trace_mul_comm]

theorem ipT_col (A B : Raw L N) :
    ipT e g β A B = (∑ j, (A *ᵥ (tagT L e g (β/2)).col j) ⬝ᵥ
      (B *ᵥ (tagT L e g (β/2)).col j)) / sectorZ L N g β := by
  rw [ipT,aveT_col,form]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]

theorem ipT_sq (A : Raw L N) :
    ipT e g β A A = (∑ j, BH.mass (A *ᵥ (tagT L e g (β/2)).col j)) / sectorZ L N g β := by
  simp only [ipT_col,field_mass]

theorem ipT_nn (A : Raw L N) : 0 ≤ ipT e g β A A := by
  rw [ipT_sq]
  exact div_nonneg (sum_nonneg fun _ _ => field_nn _) (sector_pos _ _ _ _).le

theorem ipT_cs (A B : Raw L N) :
    ipT e g β A B ^ 2 ≤ ipT e g β A A * ipT e g β B B := by
  let V := tagT L e g (β/2)
  let x (p : Config L N × Config L N) := (A *ᵥ V.col p.1) p.2
  let y (p : Config L N × Config L N) := (B *ᵥ V.col p.1) p.2
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Config L N × Config L N)) x y
  simp only [Fintype.sum_prod_type] at h
  rw [ipT_col,ipT_sq,ipT_sq,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem ipT_sub (A B C : Raw L N) :
    ipT e g β A (B-C) = ipT e g β A B - ipT e g β A C := by
  rw [ipT,Matrix.mul_sub,aveT_sub];rfl

theorem ipT_scale (A B : Raw L N) (a : ℝ) :
    ipT e g β A (a • B) = a * ipT e g β A B := by
  rw [ipT,Matrix.mul_smul,aveT_scale];rfl

theorem ipT_one (L : ℕ) :
    ipT e g β (1 : Raw L N) 1 = tagZ L e g β / sectorZ L N g β := by
  rw [ipT,transpose_one,Matrix.one_mul,aveT,Matrix.mul_one];rfl

theorem bath_sym (L : ℕ) : bath L e * sym L N = sym L N := by
  rw [sym,← Matrix.mul_assoc,bath_B]

theorem aveT_sym (L : ℕ) : aveT e g β (sym L N) = 1 := by
  rw [aveT,tagT,Matrix.mul_assoc,bath_sym,sym_paths,div_self (sector_pos _ _ _ _).ne']

theorem ipT_full (L : ℕ) : ipT e g β (sym L N) (sym L N) = 1 := by
  rw [ipT,sym_tr,sym_mul,aveT_sym]

end Dilute
