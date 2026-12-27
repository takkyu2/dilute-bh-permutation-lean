module

public import Gas.Deletion
public import Gas.UniformBound

/-!
# Uniformity on a finite symmetric group from right-swap differences
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def UniformStep (p : Perm k → ℝ) (δ : ℝ) :=
  ∀ (σ : Perm k) (i j : Fin k), i ≠ j → |p (σ * Equiv.swap i j) - p σ| ≤ δ

theorem swap_path (τ : Perm k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (p : Perm k → ℝ) (δ : ℝ),
    UniformStep p δ → ∀ σ, |p (σ * τ) - p σ| ≤ c * δ := by
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨0,le_rfl,by simp⟩
  | mul_swap τ i j ne ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨1+c,by positivity,fun p δ hp σ => ?_⟩
    rw [← mul_assoc,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (hp (σ*τ) i j ne) (h p δ hp σ))

theorem finite_mix (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ {p : Perm k → ℝ} {δ : ℝ}, 0 ≤ δ →
    (∑ σ, p σ) = 1 → UniformStep p δ → tv p (equally k) ≤ c*δ := by
  choose r hr h using (swap_path (k := k))
  let R := ∑ τ, r τ
  have hn := order_pos k
  have hs : 0 ≤ R := sum_nonneg fun _ _ => hr _
  refine ⟨1 + order k * R / 2,by positivity,?_⟩
  intro p δ hd hp hh
  have he (σ τ : Perm k) : |p τ - p σ| ≤ R * δ := by
    have hu := h (σ⁻¹*τ) p δ hh σ
    rw [mul_inv_cancel_left] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (single_le_sum (fun x _ => hr x) (mem_univ _)) hd)
  have hu (σ : Perm k) : |p σ - equally k σ| ≤ R * δ := by
    apply le_of_mul_le_mul_left _ hn
    have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun τ _ => he σ τ)
    rw [sum_sub_distrib,hp,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_univ,abs_sub_comm] at ht
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,mul_sub,equally,mul_inv_cancel₀ hn.ne']
    exact ht
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hu σ)) zero_le_two).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change order k * (R*δ)/2 ≤ _
  linarith only [hd]

theorem tagged_mix (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ {N} {p : Perm N → ℝ} {δ : ℝ}, 0 ≤ δ →
    (∑ π, p π) = 1 →
    (∀ s : Switch N, (∑ π, |p (π*s.flip) - p π|) ≤ δ) →
    ∀ e : Fin k ↪ Fin N, tv (deletedLaw p e) (equally k) ≤ c*δ := by
  obtain ⟨c,hc,h⟩ := finite_mix k
  refine ⟨c,hc,?_⟩
  intro N p δ hd hp he e
  exact h hd ((deletedLaw_sum p e).trans hp) fun σ i j hij =>
    (deletedLaw_swap p e σ i j).trans (he ⟨e i,e j,e.injective.ne hij⟩)

end Dilute
