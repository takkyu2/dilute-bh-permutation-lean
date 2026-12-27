module

public import Gas.Oscillation

/-!
# Relative normalization of prescribed cycles under swap contraction
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {p F : Perm N → ℝ} {q δ ε : ℝ}

theorem no_oscillation (x : Fin k → Fin N)
    (hf : ∀ τ σ : Perm N, (∀ i, τ (x i) = σ (x i)) → F τ = F σ)
    (hs : ∑ τ, F τ = order N) (hq : 0 ≤ q) (hd : 0 ≤ δ)
    (h : ∀ (s : Switch N) τ, |F τ - F (s.flip*τ)| ≤ q*(F τ+F (s.flip*τ))+δ)
    (he : 0 < ε) (ht : 2*k*q*(1+ε) + k*δ ≤ ε) (τ : Perm N) : |F τ-1| ≤ ε := by
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ F univ_nonempty
  have ha : 1 ≤ F σ := by
    apply le_of_mul_le_mul_left _ (order_pos N)
    rw [mul_one]
    have hu := sum_le_sum hσ
    rw [sum_const,card_univ,nsmul_eq_mul] at hu
    rw [hs] at hu
    exact hu
  let d := q*(F σ+F σ)+δ
  have hd' : 0 ≤ d := by have := zero_lt_one.trans_le ha;unfold d;positivity
  have hu (π : Perm N) : |F π-1| ≤ k*d := by
    have hv (υ : Perm N) : |F π - F υ| ≤ k*d :=
      diameter x hf hd' (fun s η => (h s η).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (add_le_add (hσ _ (mem_univ _)) (hσ _ (mem_univ _))) hq) _)) π υ
    have hw := (abs_sum_le_sum_abs (fun υ => F π-F υ) univ).trans
      (sum_le_sum fun υ _ => hv υ)
    rw [sum_sub_distrib,hs,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hw
    change |order N * F π - order N| ≤ order N * (k*d) at hw
    rw [← mul_sub_one,abs_mul,abs_of_pos (order_pos N)] at hw
    exact le_of_mul_le_mul_left hw (order_pos N)
  have hq' : 2*k*q < 1 := by
    by_contra! hq'
    have hn := le_mul_of_one_le_left (by positivity : 0 ≤ 1+ε) hq'
    linarith only [ht,hn,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd]
  have hp : F σ ≤ 1 + ε := by
    by_contra! hp
    have hh := (abs_le.mp (hu σ)).2
    unfold d at hh
    linarith only [mul_pos (sub_pos.mpr hq') (sub_pos.mpr hp),hh,ht]
  apply (hu τ).trans
  unfold d
  linarith only [ht,mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hq)]

def falling (N k : ℕ) := order N / order (N-k)

theorem falling_pos (N k : ℕ) : 0 < falling N k := div_pos (order_pos _) (order_pos _)

theorem prescribed_card (e : Slots N k) (σ : Perm k) :
    ((univ.filter (prescribed e σ)).card : ℝ) = order (N-k) := by
  have hs : univ.filter (prescribed e σ) = univ.image (joined e σ) := by
    ext π
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨extension_exists e σ π,by rintro ⟨τ,rfl⟩;exact joined_left e σ τ⟩
  rw [hs,card_image_of_injective _ (extension_unique e σ),card_univ];rfl

theorem flat_hit (e : Slots N k) (σ : Perm k) (hp : ∑ π, p π = 1) (hq : 0 ≤ q)
    (hd : 0 ≤ δ) (hv : ∀ s, violation s q p ≤ δ)
    (he : 0 < ε) (ht : 2*k*q*(1+ε)+k*(falling N k*δ) ≤ ε) :
    |falling N k * hit p (prescribed e σ) - 1| ≤ ε := by
  let f := prescribed e σ
  let U := falling N k
  let T (τ : Perm N) := U * shiftedHit p f τ
  have hf (τ υ : Perm N) (h : ∀ i, τ (e (.inl i)) = υ (e (.inl i))) : T τ = T υ := by
    simp only [T,shiftedHit,hit,f,prescribed,Equiv.Perm.mul_apply,h]
  have hs : ∑ τ, T τ = order N := by
    simp only [T,← mul_sum,shiftedHit_average hp,f,prescribed_card]
    exact div_mul_cancel₀ _ (order_pos _).ne'
  have hu : 0 < U := falling_pos _ _
  have h (s : Switch N) (τ : Perm N) :
      |T τ - T (s.flip*τ)| ≤ q*(T τ+T (s.flip*τ))+U*δ := by
    unfold T
    rw [← mul_sub,abs_mul,abs_of_pos hu]
    linarith only [mul_le_mul_of_nonneg_left (shiftedHit_step s (hv s) f τ) hu.le]
  have hh := no_oscillation (fun i => e (.inl i)) hf hs hq (mul_nonneg hu.le hd) h he ht 1
  simpa only [T,shiftedHit,mul_one] using hh

end Dilute
