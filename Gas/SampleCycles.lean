module

public import Gas.K10

/-!
# Deletion preserves the equivalence relation of cycles on the surviving names
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}

def restrictTo (e : Fin k ↪ Fin N) (π : Perm N) := (unique_induced e π).exists.choose
theorem restrict_ok (e : Fin k ↪ Fin N) (π : Perm N) : Induces e π (restrictTo e π) :=
  (unique_induced e π).exists.choose_spec

theorem reach (a : Induces e π σ) (i j : Fin k) (n : ℕ) (h : (π^n) (e i) = e j) :
    σ.SameCycle i j := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,pow_zero,Equiv.Perm.one_apply] at h
      rw [e.injective h]
    obtain ⟨l,hl,he,ha⟩ := a i
    have hle : l ≤ n := le_of_not_gt fun h' => ha n (by omega) h' ⟨j,h.symm⟩
    have h' : (π^(n-l)) (e (σ i)) = e j := by
      rw [← he,← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hle,h]
    simpa only [Equiv.Perm.sameCycle_apply_left] using ih (n-l) (by omega) (σ i) h'

theorem induces_same (a : Induces e π σ) (i j : Fin k) :
    σ.SameCycle i j ↔ π.SameCycle (e i) (e j) := by
  constructor
  · intro h
    obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ h
    clear h
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      obtain ⟨l,_,he,_⟩ := a ((σ^n) i)
      rw [← he]
      exact ih.trans (orbit_pow _ _ _)
  intro h
  obtain ⟨n,_,_,he⟩ := Equiv.Perm.SameCycle.exists_pow_eq π h
  exact reach a i j n he

theorem integral (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (f : Perm k → ℝ) :
    (∑ π, f (restrictTo e π) * p π) = ∑ σ, deletedLaw p e σ * f σ := by
  simp only [deletedLaw,sum_mul]
  rw [sum_comm (s:=(univ : Finset (Perm k)))]
  refine sum_congr rfl fun π _ => ?_
  have hv := restrict_ok e π
  rw [sum_eq_single_of_mem (restrictTo e π) (mem_univ _),ite_eq_left hv,mul_comm]
  intro τ _ hn
  rw [ite_eq_right (show ¬Induces e π τ from fun h => hn ((unique_induced e π).unique h hv)),
    zero_mul]

theorem compare (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (f : Perm k → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) :
    |(∑ π, f (restrictTo e π) * p π) - ∑ σ, equally k σ * f σ| ≤
      2*tv (deletedLaw p e) (equally k) := by
  rw [integral,tv,mul_div_cancel₀ _ two_ne_zero,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun σ _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

end Sample

end Dilute
