module

public import Gas.Flat
public import Gas.Closed

/-!
# Uniform short-event normalization as the diffusion ratio diverges
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D ε β g : ℝ}

theorem falling_eq (hk : k ≤ N) : falling N k = N.descFactorial k := by
  rw [falling,div_eq_iff (order_pos _).ne',mul_comm,order_eq,order_eq]
  exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm

theorem falling_le (hk : k ≤ N) (hρ : rho L N ≤ 2) :
    falling N k ≤ (2:ℝ)^k * side L^(3*k) := by
  rw [falling_eq hk,pow_mul,← mul_pow]
  rw [rho,div_le_iff₀ (volume_pos _),vol] at hρ
  exact le_trans (by exact_mod_cast Nat.descFactorial_le_pow N k :
    (N.descFactorial k:ℝ) ≤ (N:ℝ)^k) (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ k)

theorem loss_pos (hd : 0 < D) : 0 < lossFactor D :=
  mul_pos (bridgeFactor_pos hd) (by positivity)

theorem cold_limit (k : ℕ) (D : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∃ B : ℝ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → rho L N ≤ 2 → k ≤ N → B ≤ side L → j*side L^2 ≤ β →
    ∀ σ : Perm k, |falling N k * hit (law L N g β) (prescribed e σ) - 1| ≤ ε := by
  let m := 3*k+1
  obtain ⟨hq,hq'⟩ := cooling_range D m
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (2*k*(1+ε))
  rw [mul_zero] at hu
  obtain ⟨j,hj⟩ := (hu.eventually (eventually_lt_nhds (half_pos he))).exists
  let C := k*(2:ℝ)^k*(2*j*lossFactor D)
  refine ⟨j,max (2*D^4) (C/(ε/2)),?_⟩
  intro L N g β e r hρ hk hl hb σ
  have hs := side_pos L
  have hd := r.pos
  have hf := loss_pos hd
  have ht : (j:ℝ)*(2*window L D) ≤ β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)) hb
    rw [window,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left r.d1 (sq_nonneg (side L)),sq_nonneg (side L)]
  have hz : C / side L ≤ ε/2 := by
    rw [div_le_iff₀ hs,mul_comm]
    exact (div_le_iff₀ (half_pos he)).mp (max_le_iff.mp hl).2
  have hh : k*(falling N k*(2*j*lossFactor D / side L^m)) ≤ C / side L := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (falling_le hk hρ)
        (by positivity : 0 ≤ 2*j*lossFactor D / side L^m)) (Nat.cast_nonneg k)).trans_eq ?_
    unfold C m
    rw [pow_succ]
    field_simp
  apply flat_hit e σ (law_sum L N g β) (pow_nonneg hq j) (by positivity)
    (r.cool (max_le_iff.mp hl).1 m j ht) he
  linarith only [hh,hz,hj]

end Dilute
