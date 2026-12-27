module

public import Gas.Regime
public import Gas.Whole

/-!
# Width of the global insertion
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β D : ℝ}

theorem sweep_lower (N : ℕ) {g β : ℝ} (hβ : 0 ≤ β) (L n : ℕ) :
    sweep n (oneBody N g β (0 : Landscape L)) + (volume L)^2 ≤
      sweep (L+3) (offer N g β (0 : Landscape L)) := by
  have he : sweep (L+3) (offer N g β (0 : Landscape L)) =
      sweep (L+3) (oneBody N g β (0 : Landscape L)) + sweep (L+3) (fun x y : Site L => sameSite y x) := by
    simp only [sweep,offer,sum_add_distrib]
  rw [he,sweep_vacuum le_rfl, Nat.cast_add,Nat.cast_ofNat,← show side L ^ 3 = volume L from (vol L).symm]
  apply add_le_add
  · unfold sweep
    rw [cube_all]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => oneBody_nonneg _ _ hβ _ _ _)).trans ?_
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => oneBody_nonneg _ _ hβ _ _ _
  exact le_of_eq (by unfold side;ring)

theorem Regime.probe (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) (hn : 0 < N) :
    (N+1 : ℝ) * volume L^2 ≤ D^30 * sweep (L+3) (offer N g β (0 : Landscape L)) := by
  have hs := side_pos L
  have hd := a.pos
  let n := ⌊side L / D^4⌋₊
  have he : (n:ℝ) ≤ side L / D^4 := Nat.floor_le (by positivity)
  have hu : n ≤ L+3 := by
    have h : (n:ℝ) ≤ side L := he.trans (div_le_self hs.le (one_le_pow₀ a.d1))
    unfold side at h;exact_mod_cast h
  have hm : side L ≤ 2 * D^4 * n := by
    have hh := (div_lt_iff₀ (show 0 < D^4 by positivity)).mp
      (show side L / D^4 < n + 1 from Nat.lt_floor_add_one _)
    linarith
  have hq : 6 * (n:ℝ)^2 * meanK N g β (0 : Landscape L) ≤ N/2 := by
    have hk := le_trans (le_add_of_nonneg_right (mul_nonneg a.repulsive
      (testAvg_nonneg N g a.warm.le (0 : Landscape L) pairs pairs_nonneg))) (a.energy hn)
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 6*(n:ℝ)^2)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he 2) (by norm_num : (0:ℝ) ≤ 6)) (by positivity)).trans ?_
    have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    field_simp
    linarith [a.big,le_self_pow₀ a.d1 (show (3:ℕ) ≠ 0 by decide)]
  have h := ((add_le_add_left (sweep_coh N g β (0 : Landscape L) hu).1 (volume L ^ 2))).trans
    (sweep_lower N a.warm.le L n)
  have hv : 2 * volume L^2 ≤ D^30 * (n:ℝ)^6 := by
    rw [vol,← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hm 6)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hz := mul_le_mul_of_nonneg_right
      (show 128 ≤ D^6 from (show 128 ≤ D by linarith [a.big]).trans
        (le_self_pow₀ a.d1 (by norm_num))) (show 0 ≤ D^24*(n:ℝ)^6 by positivity)
    linarith only [hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg hd.le 30))
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ D^30 * (n:ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) N),
    le_mul_of_one_le_left (sq_nonneg (volume L)) (one_le_pow₀ (n := 30) a.d1)]

end Dilute
