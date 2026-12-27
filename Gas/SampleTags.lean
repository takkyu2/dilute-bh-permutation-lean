module

public import Gas.PaintCapacity

/-!
# Relabeling fixed names without replacement
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {N k : ℕ} {e : Fin k ↪ Fin N} {π : Perm N}
variable {S : Finset (Fin N)} {w : Perm N → ℝ}

def moved (e : Fin k ↪ Fin N) (σ : Perm N) : Fin k ↪ Fin N := e.trans σ.toEmbedding
@[simp] theorem moved_apply (e : Fin k ↪ Fin N) (σ : Perm N) (i) : moved e σ i = σ (e i) := rfl

abbrev Top (π : Perm N) (S : Finset (Fin N)) := peak (dest π S) univ

theorem redraw (x : Fin N) (F : Perm N → ℝ) :
    (N:ℝ) * ∑ σ, F σ = ∑ σ, ∑ u, F (σ*Equiv.swap x u) := by
  rw [sum_comm]
  have he (u : Fin N) : ∑ σ : Perm N, F (σ * Equiv.swap x u) = ∑ σ, F σ :=
    Equiv.sum_comp (Equiv.mulRight _) F
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem draw_one (π : Perm N) (S : Finset (Fin N)) (x : Fin N) :
    (N:ℝ) * ∑ σ : Perm N, flag (dest π S (σ x) = none) ≤ order N * Top π S := by
  rw [redraw x]
  apply le_trans (b:=∑ _σ : Perm N, Top π S)
  · apply sum_le_sum
    intro σ _
    simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    rw [Equiv.sum_comp σ (fun i => flag (dest π S i = none))]
    exact to_peak _ _ _
  rw [sum_const,card_univ,nsmul_eq_mul,order]

theorem draw_two (π : Perm N) (S : Finset (Fin N)) (x y : Fin N) :
    (N:ℝ) * ∑ σ : Perm N, flag (x ≠ y ∧ dest π S (σ x) = dest π S (σ y)) ≤
      order N * (Top π S + 1) := by
  rw [redraw x]
  apply le_trans (b:=∑ _σ : Perm N, (Top π S + 1))
  · apply sum_le_sum
    intro σ _
    let g := dest π S
    have he (u : Fin N) :
        flag (x ≠ y ∧ g ((σ*Equiv.swap x u) x) = g ((σ*Equiv.swap x u) y)) ≤
          flag (g (σ u) = g (σ y)) + flag (u = y) := by
      by_cases hu : u = y
      · exact (flag_le _).trans (by rw [show flag (u=y) = 1 by simp [flag,hu]]; exact le_add_of_nonneg_left (flag_nn _))
      by_cases hn : y = x
      · simp only [hn,ne_eq,not_true_eq_false,false_and,show flag False = 0 by simp [flag]]
        exact add_nonneg (flag_nn _) (flag_nn _)
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hn (Ne.symm hu)]
      exact (flag_mono And.right).trans (le_add_of_nonneg_right (flag_nn _))
    apply (sum_le_sum fun u _ => he u).trans
    rw [sum_add_distrib,Equiv.sum_comp σ (fun j => flag (g j = g (σ y)))]
    apply add_le_add (to_peak _ _ _)
    rw [sum_eq_single_of_mem y (mem_univ _) (fun _ _ h => by simp [flag,h])]
    simp [flag]
  rw [sum_const,card_univ,nsmul_eq_mul,order]

theorem bad_union (e : Fin k ↪ Fin N) (π : Perm N) (S : Finset (Fin N)) (σ : Perm N) :
    flag (¬Distinct (moved e σ) π S) ≤
      (∑ i, flag (dest π S (σ (e i)) = none)) +
        ∑ i, ∑ j, flag (e i ≠ e j ∧ dest π S (σ (e i)) = dest π S (σ (e j))) := by
  by_cases h : Distinct (moved e σ) π S
  · rw [show flag (¬Distinct (moved e σ) π S) = 0 by simp [flag,h]]
    exact add_nonneg (sum_nonneg fun _ _ => flag_nn _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _)
  have hu := flag_le (¬Distinct (moved e σ) π S)
  apply hu.trans
  simp only [Distinct,Function.Injective,moved_apply] at h
  rw [not_and_or] at h
  rcases h with h|h
  · push Not at h
    obtain ⟨i,hi⟩ := h
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _)
    apply le_trans _ (single_le_sum (fun _ _ => flag_nn _) (mem_univ i))
    simp [flag,hi]
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => flag_nn _)
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (mem_univ i))
  apply le_trans _ (single_le_sum (fun _ _ => flag_nn _) (mem_univ j))
  simp [flag,hij,e.injective.ne hne]

def price (k : ℕ) : ℝ := k + (k:ℝ)^2

theorem sample (e : Fin k ↪ Fin N) (π : Perm N) (S : Finset (Fin N)) :
    (N:ℝ) * (∑ σ : Perm N, flag (¬Distinct (moved e σ) π S)) ≤
      order N * price k * (Top π S + 1) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => bad_union e π S σ)
    (Nat.cast_nonneg N)).trans
  rw [sum_add_distrib,mul_add,sum_comm,sum_comm (s:=univ (α:=Perm N))]
  simp only [mul_sum]
  have h (i : Fin k) :
      (∑ σ : Perm N, ∑ j, (N:ℝ)*flag (e i ≠ e j ∧
        dest π S (σ (e i)) = dest π S (σ (e j)))) ≤ ∑ _j : Fin k, order N * (Top π S + 1) := by
    rw [sum_comm]
    exact sum_le_sum fun j _ => by rw [← mul_sum];exact draw_two π S (e i) (e j)
  have g (i : Fin k) : (∑ σ : Perm N, (N:ℝ)*flag (dest π S (σ (e i)) = none)) ≤
      order N * Top π S := by rw [← mul_sum];exact draw_one π S (e i)
  apply le_trans (add_le_add (sum_le_sum fun i _ => g i) (sum_le_sum fun i _ => h i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,price]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (order_pos N).le]

end Dilute.Route
