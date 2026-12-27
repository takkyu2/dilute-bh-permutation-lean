module

public import Gas.DetMax

/-!
# Rooted routing inequality and the number of missing slots
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

variable {c : α → V} {C r : ℝ} {J : Finset V} {w : Equiv.Perm α → ℝ}

theorem Symmetry.tail (a : Symmetry c S w) (hn : ∀ π, 0 ≤ w π) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hp : ∀ π, w π ≠ 0 → Prepared c S J C r π) :
    ∑ π, w π * flag (¬Safe c J r (missed π S)) ≤
      (∑ π, w π) * (J.card * Real.exp (-(exponent C*r))) := by
  have he := sum_le_sum (s:=S.powerset) fun K hk => a.slice hn hc hp (mem_powerset.mp hk)
  rw [sum_comm,sum_comm (s:=S.powerset)] at he
  have hh (π : Equiv.Perm α) :
      (∑ K ∈ S.powerset, w π * flag (missed π S = K) * flag (Safe c J r K)) =
        w π - w π * flag (¬Safe c J r (missed π S)) := by
    rw [sum_eq_single_of_mem (missed π S) (mem_powerset.mpr (missed_sub _ _))
      (fun K _ h => by simp [flag,h.symm])]
    by_cases h : Safe c J r (missed π S) <;> simp [flag,h]
  simp_rw [hh,← mul_sum,exact_sum] at he
  rw [← sum_mul,sum_sub_distrib] at he
  have h1 := mul_le_mul_of_nonneg_left (barrier_empty c J (exponent_pos hc) hr)
    (sum_nonneg (s:=univ) (fun π _ => hn π))
  linarith only [h1,he]

theorem Symmetry.local_loss (a : Symmetry c S w) (hn : ∀ π, 0 ≤ w π) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hp : ∀ π, w π ≠ 0 → Prepared c S J C r π) {v : V} (hv : v ∈ J) :
    ∑ π, w π * ((pool c (missed π S) v).card:ℝ) ≤
      (∑ π, w π) * (r + (J.card * Real.exp (-(exponent C*r))) * (pool c S v).card) := by
  have he (π : Equiv.Perm α) : ((pool c (missed π S) v).card:ℝ) ≤
      r + flag (¬Safe c J r (missed π S)) * (pool c S v).card := by
    by_cases h : Safe c J r (missed π S)
    · simpa [flag,h] using (h v hv).le
    have h1 : pool c (missed π S) v ⊆ pool c S v := filter_subset_filter _ (missed_sub _ _)
    simp only [flag,h,not_false_eq_true,ite_true,one_mul]
    exact (Nat.cast_le.mpr (card_le_card h1)).trans (le_add_of_nonneg_left hr)
  apply (sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (he π) (hn π)).trans
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using a.tail hn hc hr hp) (Nat.cast_nonneg _))

end Dilute.Route
