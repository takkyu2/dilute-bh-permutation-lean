module

public import Gas.Tuning
public import Gas.Displace

/-!
# Uniform energy estimates on the diffusion scale
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {g β D C M r : ℝ}

theorem Regime.ref_coeff (a : Regime L N g β D) (r : ℝ) :
    side L^2 * Dilute.coupling L g r * N / volume L ≤ D := by
  have hp := side_pos L
  rw [vol]
  field_simp
  linarith only [a.strength,mul_le_mul_of_nonneg_right (coupling_le L a.repulsive r)
    (Nat.cast_nonneg (α := ℝ) N)]

theorem Regime.ref_bound (a : Regime L N g β D) (r : ℝ) :
    side L^2 * reference L N g r ≤ D*N / 2 := by
  rw [reference]
  have h := mul_le_mul_of_nonneg_right (a.ref_coeff r) (Nat.cast_nonneg (α := ℝ) N)
  simp only [div_eq_mul_inv _ (volume L)] at h ⊢
  linarith only [h]

theorem Regime.ref_split (a : Regime L N g β D) (r : ℝ) {n k : ℕ} (hn : n+k = N) :
    side L^2 * reference L N g r ≤ side L^2 * reference L n g r + D*k := by
  have h : (n:ℝ)+k=N := by exact_mod_cast hn
  have hh : (N:ℝ)^2 ≤ n^2 + 2*(N:ℝ)*k := by rw [← h]; nlinarith
  have ha := coupling_pos L a.repulsive r
  have hv := volume_pos L
  rw [reference,reference]
  have hx := mul_le_mul_of_nonneg_right hh (show 0 ≤ side L^2 * Dilute.coupling L g r / volume L by
    positivity)
  have hy := mul_le_mul_of_nonneg_right (a.ref_coeff r) (Nat.cast_nonneg (α := ℝ) k)
  simp only [div_eq_mul_inv _ (volume L)] at hx hy ⊢
  linarith only [hx,hy]

def bulk (D C : ℝ) := 2*D^2 + 24 * reach D C ^ 2

theorem bulk_nn (D C : ℝ) : 0 ≤ bulk D C := by unfold bulk;positivity

theorem Regime.scaled_size (a : Regime L N g β D) (b : Tuned D C M)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ C) :
    side L^2 * size L N g (side L/M) c ^ 2 ≤ reach D C ^ 2 / M^2 := by
  rw [← mul_pow,← div_pow]
  have hr := side_pos L
  apply pow_le_pow_left₀ (mul_nonneg hr.le
    (size_nn _ _ a.repulsive (b.range L).1.le hc))
  exact (mul_le_mul_of_nonneg_left (a.size_cap b hc') hr.le).trans_eq (by field_simp)

theorem Regime.scaled_free (a : Regime L N g β D) (b : Tuned D C M) :
    side L^2 * pot (extH N g (0 : Landscape L)) β ≤
      side L^2 * reference L N g (side L/M) + bulk D C * N / M^2 := by
  obtain ⟨hr,hu⟩ := b.range L
  have hr' := a.ref_bound (side L/M)
  have hp := mul_le_mul hr' (a.loss_cap b) (loss_nn _ _ a.repulsive _)
    (by have := a.pos;positivity)
  have hs := mul_le_mul_of_nonneg_left (a.scaled_size b zero_le_two b.c2)
    (Nat.cast_nonneg (α := ℝ) N)
  have hh := mul_le_mul_of_nonneg_left
    (upper_free N a.repulsive hr.le hu a.warm (a.small_loss b) (a.small_size b b.c2))
    (sq_nonneg (side L))
  unfold bulk
  simp only [div_eq_mul_inv _ (M^2)] at hp hs ⊢
  linarith only [hp,hs,hh]


variable {ι : Type} [Fintype ι] {v : ι → Config L N → ℝ} {Z : ℝ} {p : Law (Config L N)}

theorem Ensemble.scaled_lower (av : Ensemble v Z p) (c : Local p C)
    (a : Regime L N g β D) (b : Tuned D C M) :
    side L^2 * reference L N g (side L/M) - D*(6*M^2)^3 / 2 -
        12*C*reach D C ^ 2 * N / M^2 + side L^2 * chargeMean g (side L/M) v Z
      ≤ side L^2 * form v Z (pathGen L N g) := by
  obtain ⟨hr,hu⟩ := b.range L
  have hh := mul_le_mul_of_nonneg_left
    (av.lower c a.repulsive hr.le hu (a.small_size b le_rfl) b.heat) (sq_nonneg (side L))
  have hc := b.c0
  have he := mul_le_mul_of_nonneg_left (a.scaled_size b b.c0 le_rfl) (show 0 ≤ C*N by positivity)
  have ht := mul_le_mul_of_nonneg_right (a.ref_coeff (side L/M)) (show 0 ≤ (6*M^2)^3 by positivity)
  simp only [div_eq_mul_inv _ (volume L),div_eq_mul_inv _ (M^2)] at hh he ht ⊢
  linarith only [hh,he,ht]

theorem scaled_excess {x f u B m : ℝ} (hm' : m ≤ 1/2)
    (hu : m*u ≤ B) (hb : 0 ≤ B) (hf : (1-m)*x ≤ f) (h : f ≤ u+B) :
    x ≤ u + 4*B := by
  by_contra! he
  linarith only [hu,hf,h,he,mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ x-u by linarith only [hb,he])]

end Dilute
