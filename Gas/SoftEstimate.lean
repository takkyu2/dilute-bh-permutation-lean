module

public import Gas.SoftForms
public import Gas.SoftMoment
public import Gas.BulkRemoval

/-!
# Endpoint thermal traces and arbitrary depletion
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D s R : ℝ} {p : Landscape L}

def exTest (p : Landscape L) (s : ℝ) (m : Fock L N) := Real.exp (s*countW p m)

theorem thermal_form_bound {κ : Type} [Fintype κ] (T : Matrix κ (Fock L N) ℝ) (g β : ℝ)
    {a b : ℝ} (he : ∀ v, a*((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) ≤ b*tilted p s v) :
    a*(bare L N g β * (Tᵀ*T)).trace ≤ b*(sectorZ L N g β * testAvg (N:=N) g β 0 (exTest p s)) := by
  obtain ⟨U,E,hu,ha⟩ := split_real (ext_symm N g (0 : Landscape L))
  rw [testAvg,Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,sectorZ,
    mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) β).ne',bare,
    thermal_form hu ha,trace_spectral,trace_spectral,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm a,mul_left_comm b,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  apply (he _).trans_eq
  congr 1
  simp only [tilted,dotProduct,mulVec_diagonal,exTest,sq]
  exact sum_congr rfl fun i _ => by ring

def softBudget (L N : ℕ) (D s R : ℝ) := 2*Real.exp (s*(8*(D^17*rho L N)*R))

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem tiny (hs' : 2*s ≤ 1/D^2) : s ≤ 1 := by
  linarith only [hs',div_le_self (show (0:ℝ) ≤ 1 by norm_num) (one_le_pow₀ a.d1 (n:=2))]

theorem soft_all (k : ℕ) (hp : Soft (g*rho L N) p) (hs : 0 < s) (hs' : 2*s ≤ 1/D^2)
    (hr : (∑ x, p x) ≤ R) :
    testAvg (N:=N-k) g β 0 (exTest p s) ≤ Real.exp (3*k)*softBudget L N D s R := by
  have hd := a.d0
  have hρ := a.ρ
  have hr0 := (sum_nonneg fun x _ => hp.nn x).trans hr
  have hb : 1 ≤ softBudget L N D s R :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))
  by_cases hj : 3*N ≤ 4*(N-k)
  · refine (a.soft_moment (Nat.sub_le _ _) hj hp hs hs').trans ?_
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans hb) (Real.one_le_exp (by positivity)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr (by positivity)) hs.le)) zero_le_two
  have hk : ((N-k:ℕ):ℝ) ≤ 3*k := by exact_mod_cast (by omega : N-k ≤ 3*k)
  rw [testAvg_diag]
  apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le hb)
  calc
    _ ≤ ∑ m : Fock L (N-k), Gibbs (extH (N-k) g 0) β m m * Real.exp (3*k) := by
      exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left (count_cap p hp.le m) hs.le).trans
          ((mul_le_of_le_one_left (Nat.cast_nonneg _) (a.tiny hs')).trans hk)))
            (Gibbs_pos_diag _ a.warm.le _ m)
    _ = _ := by rw [← sum_mul,show (∑ m : Fock L (N-k), Gibbs (extH (N-k) g 0) β m m) = 1
                     from Gibbs_trace (ext_symm _ _ _) _,one_mul]

end Bulk

end Dilute
