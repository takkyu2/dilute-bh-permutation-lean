module

public import Gas.Orbit

/-!
# Comparing full symmetrization and zero-mode selection, orbit by orbit
-/
@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ} (e : Slots N k) (v : Config L N → ℝ)

def selectZero (X : Config L N) := if tags e X = 0 then v X else 0

def crossTerm (X Y : Config L N) :=
  v X * v Y - 2 * selectZero e v X * v Y + selectZero e v X ^ 2 - miss e Y * v X ^ 2

theorem cross_pair (hv : stable e v) (X : Config L N) (σ : Perm N) :
    crossTerm e v X (X ∘ σ) + crossTerm e v (X ∘ σ) X ≤ 0 := by
  unfold crossTerm selectZero miss
  by_cases h : tags e X = 0 <;> by_cases t : tags e (X ∘ σ) = 0
  · rw [hv.agree e X σ (h.trans t.symm)]
    simp only [h,t,ite_true]
    linarith
  all_goals simp only [h,t,ite_true,ite_false]; nlinarith [sq_nonneg (v X - v (X ∘ σ))]

theorem cross_sum (hv : stable e v) :
    ∑ X, ∑ σ : Perm N, crossTerm e v X (X ∘ σ) ≤ 0 := by
  have hr : (∑ X, ∑ σ : Perm N, crossTerm e v (X ∘ σ) X) =
      ∑ X, ∑ σ : Perm N, crossTerm e v X (X ∘ σ) := by
    rw [sum_comm,sum_comm (f := fun X (σ : Perm N) => crossTerm e v X (X ∘ σ))]
    refine Fintype.sum_equiv (Equiv.inv (Perm N)) _ _ fun σ => ?_
    refine Fintype.sum_equiv (rename σ) _ _ fun X => ?_
    simp [rename_apply,Function.comp_def]
  have h := sum_nonpos (s := univ) fun X _ =>
    sum_nonpos (s := univ) fun (σ : Perm N) _ => cross_pair e v hv X σ
  simp only [sum_add_distrib,hr] at h
  linarith only [h]

theorem sym_square (L N : ℕ) (f : Config L N → ℝ) :
    (∑ X, ((sym L N *ᵥ f) X)^2) = ∑ X, f X * (sym L N *ᵥ f) X := by
  simp only [sq]
  change (sym L N *ᵥ f) ⬝ᵥ (sym L N *ᵥ f) = f ⬝ᵥ (sym L N *ᵥ f)
  rw [dotProduct_mulVec,← mulVec_transpose,sym_tr,mulVec_mulVec,sym_mul,dotProduct_comm]

theorem orbit_projection (hv : stable e v) :
    N * (∑ X, ((sym L N *ᵥ v) X - selectZero e v X)^2) ≤
      k * ∑ X, countOut X * v X ^ 2 := by
  have h := cross_sum e v hv
  simp only [crossTerm,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,
    project_sum v,mulVec_mulVec,← sym.eq_def,sum_const,card_univ,nsmul_eq_mul,← order.eq_def] at h
  apply le_of_mul_le_mul_left _ (order_pos N)
  have hh := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) (Nat.cast_nonneg N)
  have hm := sum_le_sum (s := univ) fun X _ =>
    mul_le_mul_of_nonneg_right (miss_bound e X) (sq_nonneg (v X))
  simp only [mul_assoc,← mul_sum] at hm
  refine le_trans ?_ (le_trans hh (hm.trans_eq ?_))
  · simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sym_square,mul_sum]
    simp only [← sum_sub_distrib,← sum_add_distrib]
    simp only [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro X _
    ring
  · ring

end Dilute
