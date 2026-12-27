module

public import Gas.DetBound
public import Gas.DetBarrier

/-!
# Exponential tail for the maximum loss, with no normalization of the weights
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def exponent (C : ℝ) := Real.log (1+1/(4*C+1))

variable {c : α → V} {C b r : ℝ} {J : Finset V} {w : Equiv.Perm α → ℝ}

theorem exponent_pos (hc : 0 ≤ C) : 0 < exponent C :=
  Real.log_pos (lt_add_of_pos_right _ (by positivity))

omit [Fintype V] in
theorem barrier_control (J : Finset V) (hc : 0 ≤ C) (r : ℝ) :
    control C (barrier J (exponent C) r) := by
  intro v n
  by_cases hv : v ∈ J
  · simp only [barrier,hv,ite_true,Nat.cast_succ]
    let y := Real.exp (exponent C * ((n:ℝ) - r))
    have hy : 0 ≤ y := (Real.exp_pos _).le
    have hp : 0 < 4*C+1 := by positivity
    have hm : 4*C*(y/(4*C+1)) ≤ y :=
      by rw [← mul_div_assoc,div_le_iff₀ hp];linarith
    have he : Real.exp (exponent C * ((n:ℝ)+1-r)) = y + y/(4*C+1) := by
      rw [show exponent C * ((n:ℝ)+1-r) = exponent C*((n:ℝ)-r) + exponent C by ring,
        Real.exp_add,show Real.exp (exponent C) = 1+1/(4*C+1) from
          Real.exp_log (by positivity)]
      unfold y;ring
    rw [he]
    change max 0 (1-(y+y/(4*C+1))) + 4*C*(max 0 (1-y)-max 0 (1-(y+y/(4*C+1)))) ≤ 1
    have he' := (barrier_test J (exponent_pos hc) r).down v n
    simp only [barrier,hv,ite_true,Nat.cast_succ,he] at he'
    by_cases h : 0 ≤ 1-y
    · rw [max_eq_right h]
      have hh : 1-y-max 0 (1-(y+y/(4*C+1))) ≤ y/(4*C+1) := by
        linarith only [le_max_right (0:ℝ) (1-(y+y/(4*C+1)))]
      have hs := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*C by positivity)
      have ht : max 0 (1-(y+y/(4*C+1))) ≤ 1-y := by
        rw [max_eq_right h] at he'
        exact he'
      linarith only [hs,hm,ht]
    have hn : 1-(y+y/(4*C+1)) ≤ 0 := by linarith [div_nonneg hy hp.le]
    rw [max_eq_left (le_of_not_ge h),max_eq_left hn];norm_num
  simp [barrier,hv]

def Prepared (c : α → V) (S : Finset α) (J : Finset V) (C r : ℝ) (π : Equiv.Perm α) :=
  ∀ K ⊆ S, Closed π K → Safe c J r K → ∀ v ∈ J, Resistance c (S \ K) π C v

theorem Symmetry.slice (a : Symmetry c S w) (hn : ∀ π, 0 ≤ w π) (hc : 0 ≤ C)
    (hp : ∀ π, w π ≠ 0 → Prepared c S J C r π) (hk : K ⊆ S) :
    ∑ π, w π * contribution π S K (productTest c (barrier J (exponent C) r)) ≤
      ∑ π, w π * flag (missed π S = K) * flag (Safe c J r K) := by
  let f := barrier J (exponent C) r
  have hf := barrier_test J (exponent_pos hc) r
  rw [a.test hf,← sum_mul,← a.missed_law hk,sum_mul]
  apply sum_le_sum
  intro π _
  by_cases hw : w π = 0
  · simp [hw]
  by_cases he : Closed π K
  · rw [mul_assoc (w π * flag _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn _) (flag_nn _))
    by_cases hs : Safe c J r K
    · rw [show flag (Safe c J r K) = 1 by simp [flag,hs],mul_one]
      have hu (v : V) : (∀ n, f v n = 1) ∨ Resistance c (S \ K) π C v := by
        by_cases hv : v ∈ J
        · exact Or.inr (hp π hw K hk he hs v hv)
        exact Or.inl fun n => by simp [f,barrier,hv]
      simpa only [mem_univ,ite_true,productTest] using
        (hf.stages hc (barrier_control J hc r) univ K hu).2
    rw [barrier_zero (exponent_pos hc) hs,zero_mul]
    exact mul_nonneg (base_nn _ _ _) (flag_nn _)
  simp [flag,he]

end Dilute.Route
