module

public import Gas.Specified

/-!
# Orbit averages in a real one-particle basis starting with the constant mode
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def outside (x : Site L) : ℝ := if x = 0 then 0 else 1
def countOut (X : Config L N) := ∑ i, outside (X i)

theorem count_perm (X : Config L N) (σ : Perm N) : countOut (X ∘ σ) = countOut X :=
  Equiv.sum_comp σ (outside ∘ X)

def miss (e : Slots N k) (X : Config L N) : ℝ := if tags e X = 0 then 0 else 1

theorem single_out (X : Config L N) (i : Fin N) :
    N * (∑ σ : Perm N, outside (X (σ i))) = order N * countOut X := by
  have h (j : Fin N) : (∑ σ : Perm N, outside (X (σ i))) =
      ∑ σ : Perm N, outside (X (σ j)) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => ?_
    simp
  calc
    _ = ∑ _j : Fin N, ∑ σ : Perm N, outside (X (σ i)) := by simp
    _ = ∑ j : Fin N, ∑ σ : Perm N, outside (X (σ j)) := sum_congr rfl fun j _ => h j
    _ = _ := by
      rw [sum_comm]
      change (∑ σ : Perm N, countOut (X ∘ σ)) = _
      simp [count_perm,order]

variable (e : Slots N k)

theorem miss_union (X : Config L N) :
    miss e X ≤ ∑ i, outside (X (e (.inl i))) := by
  have hn (i : Fin k) (_ : i ∈ univ) : 0 ≤ outside (X (e (.inl i))) := by
    unfold outside; split <;> norm_num
  unfold miss
  split_ifs with h
  · exact sum_nonneg hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change X (e (.inl i)) ≠ 0 at hi
  exact le_trans (by simp [outside,hi] : (1:ℝ) ≤ outside (X (e (.inl i))))
    (single_le_sum hn (mem_univ i))

theorem miss_bound (X : Config L N) :
    N * (∑ σ : Perm N, miss e (X ∘ σ)) ≤ k * (order N * countOut X) := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun (σ : Perm N) _ => miss_union e (X ∘ σ))
    (Nat.cast_nonneg N)).trans_eq ?_
  rw [sum_comm,mul_sum]
  simp only [Function.comp_apply,single_out,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def stable (v : Config L N → ℝ) :=
  ∀ (τ : Perm (N-k)) X, v (X ∘ joined e 1 τ) = v X

theorem stable.agree {v : Config L N → ℝ} (hv : stable e v)
    (X : Config L N) (σ : Perm N) (h : tags e X = tags e (X ∘ σ)) :
    v X = v (X ∘ σ) := by
  let Y := X ∘ σ
  have hc (x : Site L) : Fintype.card {i // rest e Y i = x} =
      Fintype.card {i // rest e X i = x} := by
    have he := Equiv.sum_comp σ (fun i => if X i = x then 1 else (0:ℝ))
    change (∑ i, if Y i = x then 1 else (0:ℝ)) = _ at he
    rw [sum_slots e,sum_slots e (fun i => if X i = x then 1 else (0:ℝ))] at he
    have ht (i : Fin k) : X (e (.inl i)) = Y (e (.inl i)) := congrFun h i
    simp only [ht,add_right_inj,sum_boole] at he
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact_mod_cast he
  let a := fun x => Fintype.equivOfCardEq (hc x)
  let τ := Equiv.ofFiberEquiv a
  have he : X ∘ joined e 1 τ = Y := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => rw [Function.comp_apply,joined_left]; exact congrFun h i
    | inr i => rw [Function.comp_apply,joined_right]; exact Equiv.ofFiberEquiv_map a i
  exact (hv τ X).symm.trans (congrArg v he)

end Dilute
