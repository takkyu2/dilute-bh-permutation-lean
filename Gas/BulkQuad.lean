module

public import Gas.Bulk

/-!
# Comparing the local repulsion at arbitrary bounded coupling with a dyadic trial
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


theorem compare_coupling : 0 < g/D^4 ∧ g/D^4 ≤ g := by
  have hg := a.coupling
  have hd := a.d0
  exact ⟨by positivity,div_le_self hg.le (one_le_pow₀ a.d1)⟩

theorem quad (j : ℕ) (hl : 2^k ≤ L+3) : Quad L j (2^k) g (1/(2*D^4)) := by
  intro f
  obtain ⟨hp,he⟩ := a.compare_coupling
  have hq := quad_dyadic j hp a.small_g k hl f
  let Q := cube L (2^k)
  have hc : 1/2 ≤ dyadCoeff (2^k) (g/D^4) := by
    linarith only [a.small_g,(dyadCoeff_bounds hp (by positivity : 0 < (2:ℕ)^k)).1]
  have hn : 0 ≤ secondCount (2^k) f := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : 0 ≤ boxMass Q f := sum_nonneg fun X _ => mul_nonneg
    (by unfold localN; exact sum_nonneg fun _ _ => by unfold pop; positivity) (sq_nonneg _)
  have hr : 0 ≤ boxPairs Q f := sum_nonneg fun X _ =>
    mul_nonneg (pairs_local_nonneg _ _) (sq_nonneg _)
  have ht : g*(1/(2*D^4)*secondCount (2^k) f) = g/D^4*(1/2*secondCount (2^k) f) := by
    have hd := a.d0;field_simp
  rw [mul_sub,ht]
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hn) hp.le
  unfold cubicCost at hq ⊢
  unfold Q at *
  linarith only [hq,hx,mul_le_mul_of_nonneg_right he hs,
    mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity : 0 ≤ ((2^k:ℕ):ℝ)^3) hr)]

theorem local_tangent (j : ℕ) (hl : 2^k ≤ L+3) (w : Landscape L) (x : Site L) (r : ℝ) :
    (g/D^4) * ((999999/1000000) * (2*r*cubeSum (2^k) (occupationMean j g β w) x - r^2) -
        cubeSum (2^k) (occupationMean j g β w) x) ≤
    ((2^k:ℕ):ℝ)^3 * cubeSum (2^k) (siteCost j g β w) x := by
  obtain ⟨hp,he⟩ := a.compare_coupling
  have hh := sum_le_sum (s := univ) fun (m : Fock L j) _ =>
    sharp_tangent hp a.small_g hl (moved (halfCol g β w m) x) r
  simp only [← mul_sum, sum_sub_distrib,sum_add_distrib,thermal_cube_mass,thermal_cube_pairs,
    moved_total,thermal_internal] at hh
  have hu : 0 ≤ cubeSum (2^k) (contactMean j g β w) x :=
    sum_nonneg fun _ _ => contactMean_nonneg _ _ a.warm.le _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (edgeSum_le j g β w hl x) (by positivity))
  have ht := total_pos (ext_symm j g w) β
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg ht.le (by positivity : 0 ≤ ((2^k:ℕ):ℝ)^3)) hu)]

end Bulk

end Dilute
