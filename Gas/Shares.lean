module

public import Gas.SamplePair

/-!
# Histograms of cycle classes on an arbitrary finite alphabet
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}
variable {V : Type} [Fintype V] [DecidableEq V] {x : Fin k → V}

def number (x : Fin k → V) (v : V) := (univ.filter fun i => x i = v).card

def share (x : Fin k → V) (v : V) := (number x v:ℝ) * (k:ℝ)⁻¹

omit [Fintype V] in
theorem share_nn (x : Fin k → V) (v : V) : 0 ≤ share x v := by unfold share;positivity

omit [Fintype V] in
theorem share_repr (x : Fin k → V) (v : V) :
    share x v = (∑ i, flag (x i = v)) * (k:ℝ)⁻¹ := by rw [sum_flag];rfl

theorem total (x : Fin k → V) (hk : 0 < k) : ∑ v, share x v = 1 := by
  simp only [share_repr,← sum_mul]
  rw [sum_comm]
  have h (i) : (∑ v, flag (x i = v)) = 1 := by
    rw [sum_eq_single_of_mem (x i) (mem_univ _) (fun _ _ h => by simp [flag,h.symm])]
    simp [flag]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr hk).ne'

def Coding (σ : Perm k) (x : Fin k → V) : Prop :=
  ∀ i j, σ.SameCycle i j ↔ x i = x j

theorem words (π : Perm N) : Coding π (orbit π) := by
  intro i j
  refine ⟨orbit_eq,fun h => mem_orbit.mp ?_⟩
  rw [h]
  exact orbit_self _ _

theorem sample_words (e : Fin k ↪ Fin N) (π : Perm N) :
    Coding (restrictTo e π) (orbit π ∘ e) := fun i j =>
  (induces_same (restrict_ok e π) i j).trans (words π _ _)

omit [Fintype V] in
theorem Coding.size (a : Coding σ x) (i : Fin k) : number x (x i) = len σ i := by
  rw [len,number]
  congr 1
  ext j
  simp [a i j,eq_comm]

def histogram (x : Fin k → V) : Shape :=
  (univ.filter fun v => 0 < number x v).val.map (number x)

theorem Coding.hist (a : Coding σ x) : histogram x = profile σ := by
  refine cycleCensus_ext ?_ (profile_pos σ) ?_
  · intro j hj
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hj
    exact (mem_filter.mp hv).2
  intro f
  rw [cycleCensus_perm,cycleCensus,histogram,Multiset.map_map,sum_map_val,
    ← Finset.sum_fiberwise univ x (fun i => f (len σ i)),sum_filter]
  apply sum_congr rfl
  intro v _
  have hh (i) (hi : i ∈ univ.filter fun i => x i = v) : f (len σ i) = f (number x v) := by
    rw [← a.size i,(mem_filter.mp hi).2]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  change (if 0 < number x v then _ else _) = (number x v:ℝ) * f (number x v)
  by_cases h : 0 < number x v
  · rw [ite_eq_left h];rfl
  rw [ite_eq_right h,Nat.eq_zero_of_not_pos h,Nat.cast_zero,zero_mul]

theorem share_product (x : Fin k → V) (y : Fin m → V) :
    ∑ v, share x v * share y v =
      (∑ i, ∑ j, flag (x i = y j)) * (k:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
  have hh (v) : share x v * share y v =
      (∑ i, ∑ j, flag (x i = v) * flag (y j = v)) * (k:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
    simp only [share_repr,← mul_sum,← sum_mul]
    ring
  simp only [hh,← sum_mul]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (x i) (mem_univ _) (fun v _ hv => by simp [flag,hv.symm])]
  simp [flag,eq_comm]

end Sample

end Dilute
