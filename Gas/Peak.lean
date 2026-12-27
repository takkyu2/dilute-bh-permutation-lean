module

public import Gas.ExcursionSplit
public import Gas.TipUpper

/-!
# The largest excursion through a prescribed set, counting all misses as one class
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α γ : Type} [Fintype α] [DecidableEq α]
variable {π σ : Equiv.Perm α} {S K : Finset α} {i j z : α}

variable {β : Type} [Fintype β] [Nonempty β]

def count (f : α → β) (I : Finset α) (z : β) := ∑ i ∈ I, flag (f i = z)
def peak (f : α → β) (I : Finset α) := ⨆ z, count f I z

def pairs (f : α → β) (I : Finset α) :=
  ∑ i ∈ I, ∑ j ∈ I, flag (f i = f j)

omit [Fintype α] [DecidableEq α] [Nonempty β] in
theorem to_peak (f : α → β) (I : Finset α) (z : β) : count f I z ≤ peak f I :=
  le_ciSup (Set.finite_range _).bddAbove z

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem peak_le {f : α → β} {I : Finset α} {r : ℝ} (h : ∀ z, count f I z ≤ r) :
    peak f I ≤ r := ciSup_le h

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem peak_card (f : α → β) (I : Finset α) : peak f I ≤ I.card := by
  apply peak_le
  intro z
  exact (sum_le_sum (s:=I) (fun i _ => flag_le (f i = z))).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one])

omit [Fintype α] [DecidableEq α] in
theorem peak_nn (f : α → β) (I : Finset α) : 0 ≤ peak f I := by
  obtain ⟨z⟩ := ‹Nonempty β›
  exact le_trans (sum_nonneg fun _ _ => flag_nn _) (to_peak f I z)

omit [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] in
theorem count_sq (f : α → β) (I : Finset α) (z : β) : count f I z ^ 2 ≤ pairs f I := by
  rw [sq,count,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : f i = z
  · simp [h,flag,eq_comm]
  simp only [flag,h,ite_false,zero_mul]
  exact flag_nn _

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem peak_pairs (f : α → β) (I : Finset α) {t : ℝ} (ht : 0 < t) :
    2*t * peak f I ≤ t^2 + pairs f I := by
  apply (le_div_iff₀' (by positivity : 0 < 2*t)).mp
  apply peak_le
  intro z
  rw [le_div_iff₀' (by positivity)]
  linarith only [count_sq f I z,sq_nonneg (count f I z - t)]

variable {V : Type} [DecidableEq V] {c : α → V} {v : V} {w : Equiv.Perm α → ℝ}

omit [DecidableEq V] in
theorem Symmetry.cost (a : Symmetry c S w) (hn : ∀ π, 0 ≤ w π)
    (hi : i ∈ S) (hj : j ∈ S) (he : c i = c j) :
    ∑ π, w π * flag (dest π S i = dest π S j) ≤
      ∑ π, w π * (flag (i = j) + flag (i ∈ missed π S) + flag (j ∈ missed π S)) := by
  rw [← a.change hi hj he (fun π =>
    flag (i = j) + flag (i ∈ missed π S) + flag (j ∈ missed π S))]
  refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (hn π)
  have h := fun h => collision (π:=π) hi hj h
  unfold flag
  split_ifs <;> first | norm_num;done | tauto

theorem Symmetry.pairs_bound (a : Symmetry c S w) (hn : ∀ π, 0 ≤ w π) (v : V) :
    ∑ π, w π * pairs (dest π S) (pool c S v) ≤
      ∑ π, w π * ((pool c S v).card + 2 * ((pool c S v).card:ℝ) *
        ((pool c (missed π S) v).card:ℝ)) := by
  let I := pool c S v
  have hs (π : Equiv.Perm α) : (∑ i ∈ I, flag (i ∈ missed π S)) =
      ((pool c (missed π S) v).card:ℝ) := by
    rw [sum_flag (fun i => i ∈ missed π S)]
    congr 2
    ext i
    simp only [I,mem_filter,in_pool]
    have he := fun e : i ∈ missed π S => missed_sub π S e
    tauto
  have he (π : Equiv.Perm α) :
      ∑ i ∈ I, ∑ j ∈ I, (flag (i = j) + flag (i ∈ missed π S) + flag (j ∈ missed π S)) =
        (I.card:ℝ) + 2*I.card*((pool c (missed π S) v).card:ℝ) := by
    have hi (i) (h : i ∈ I) : (∑ j ∈ I, flag (i = j)) = 1 := by
      rw [sum_eq_single_of_mem i h (fun j _ ne => by simp [flag,ne.symm])]
      simp [flag]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hs]
    rw [sum_congr rfl hi,sum_const,nsmul_eq_mul]
    ring
  change ∑ π, w π * pairs (dest π S) I ≤ ∑ π, w π * ((I.card:ℝ) + 2*I.card*((pool c (missed π S) v).card:ℝ))
  simp_rw [← he,pairs,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=I)]
  apply sum_le_sum
  intro i hi
  rw [sum_comm,sum_comm (s:=univ) (t:=I)]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hi,hi'⟩ := (in_pool _ _).mp hi
  obtain ⟨hj,hj'⟩ := (in_pool _ _).mp hj
  exact a.cost hn hi hj (hi'.trans hj'.symm)

end Dilute.Route
