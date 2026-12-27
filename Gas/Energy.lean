module

public import Gas.Frequency
public import Gas.Canonical

/-!
# Canonical kinetic energy at and beyond box diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {β g : ℝ}

theorem mass_ideal (L : ℕ) (hβ : 0 < β) (π : Perm N) :
    mass L 0 β π = ∑ X : Config L N, ∏ i, walk L β (X i) (X (π i)) := by
  rw [mass_eq,paths_free hβ]
  rfl

theorem ideal_mass_cap (hβ : side L ^ 2 / 2 ≤ β) (π : Perm N) :
    mass L 0 β π ≤ 1.003 ^ N := by
  have hs := side_pos L
  have hv := volume_pos L
  have hb : 0 < β := lt_of_lt_of_le (by positivity) hβ
  rw [mass_ideal _ hb]
  calc
    _ ≤ ∑ _ : Config L N, ∏ _ : Fin N, 1.003 / volume L := by
      refine sum_le_sum fun X _ => Finset.prod_le_prod₀
        (fun _ _ => walk_nonneg hb.le _ _) fun i _ => ?_
      exact (le_div_iff₀' hv).mpr (mix_half hβ _ _).2
    _ = _ := by
      simp only [prod_const,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,
        div_pow]
      rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      exact mul_div_cancel₀ _ (pow_ne_zero N hv.ne')

theorem ideal_sector_cap (N : ℕ) (hβ : side L ^ 2 / 2 ≤ β) :
    sectorZ L N 0 β ≤ 1.003 ^ N := by
  apply le_of_mul_le_mul_left _ (order_pos N)
  rw [← norm_eq, totalMass]
  simpa only [sum_const,card_univ,nsmul_eq_mul,order] using
    (sum_le_sum (s := (univ : Finset (Perm N))) fun π _ => ideal_mass_cap hβ π)

theorem free_pot_lower (N : ℕ) (hβ : side L ^ 2 ≤ β) :
    -(0.003 * N / β) ≤ pot ((1/2:ℝ) • freeK L N) β := by
  have hs := side_pos L
  have hb : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have ht : total ((1/2:ℝ) • freeK L N) β = sectorZ L N 0 (β/2) := by
    rw [total, thermal, smul_smul, freeK, sectorZ, total, thermal, show -β*(1/2) = -(β/2) by ring]
  have hz : 0 < sectorZ L N 0 (β/2) := total_pos (ext_symm _ _ _) _
  have h := Real.log_le_log hz (ideal_sector_cap N (by linarith : side L ^ 2 / 2 ≤ β/2))
  rw [Real.log_pow] at h
  rw [pot,ht,← neg_div]
  apply div_le_div_of_nonneg_right _ hb.le
  linarith only [h, mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.003)) (Nat.cast_nonneg (α := ℝ) N)]

def A (L N : ℕ) (g : ℝ) := g * N / side L

theorem kinetic_cap (N : ℕ) (hg : 0 ≤ g) (hβ : side L ^ 2 ≤ β) :
    meanK N g β (0 : Landscape L) ≤ N * (A L N g + 0.006) / side L^2 := by
  have hs := side_pos L
  have hb : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have he : ((1/2:ℝ) • freeK L N)ᵀ = (1/2:ℝ) • freeK L N := by
    rw [transpose_smul,freeK,ext_symm]
  have h := pot_comparison (ext_symm N g (0 : Landscape L)) he hb
  have heq : (1/2:ℝ) • freeK L N - extH N g (0 : Landscape L) =
      (1/2:ℝ) • freeK L N - (freeK L N + g • diagonal pairs) := by
    rw [ext_split,show countW (0 : Landscape L) (N := N) = (fun _ => 0) from funext count_zero,
      diagonal_zero,add_zero]
  rw [heq,mul_sub,mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_add,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul, ← meanK, ← testAvg] at h
  have hh := ext_trial N g hb (0 : Landscape L)
  simp only [Pi.zero_apply,sum_const_zero,mul_zero,add_zero] at hh
  have hc : meanK N g β (0 : Landscape L) ≤ g*N*rho L N + 0.006*N / β := by
    have he' := free_pot_lower N hβ
    rw [div_eq_mul_inv] at he' ⊢
    linarith only [h, hh,trial_le L N hg,he',
      mul_nonneg hg (testAvg_nonneg N g hb.le (0 : Landscape L) pairs pairs_nonneg)]
  apply hc.trans
  apply (add_le_add_right (div_le_div_of_nonneg_left (by positivity : 0 ≤ 0.006*(N:ℝ))
    (sq_pos_of_pos hs) hβ) _).trans_eq
  rw [rho,vol,A]
  field_simp

end Dilute
