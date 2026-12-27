module

public import Gas.BulkQuad

/-!
# Density contraction with a comparison coupling and a rescaled box
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}
namespace Bulk
section
variable (a : Bulk L N g β h D)
include a

theorem cube_cap {ρ M : ℝ} {j : ℕ}
    (hp : 0 < ρ) (hM : 0 ≤ M) {k : ℕ} (hl : 2^k ≤ L+3)
    (hn : 580 ≤ ((2^k:ℕ):ℝ)^3*ρ) (w : Landscape L)
    (hd : ∀ x, (lap L *ᵥ occupationMean j g β w) x / 2 + siteCost j g β w x ≤
      1003/1000 * ((g/D^4)*ρ) * occupationMean j g β w x + (g/D^4)*ρ/10^7 * (ρ+M))
    (x : Site L) : cubeSum (2^k) (occupationMean j g β w) x ≤
      (10048/10000*ρ + M/10^6) * ((2^k:ℕ):ℝ)^3 := by
  obtain ⟨b,_,hm⟩ := exists_max_image univ (cubeSum (2^k) (occupationMean j g β w))
    univ_nonempty
  apply (hm x (mem_univ _)).trans
  exact cap_arithmetic a.compare_coupling.1 hp (by positivity) hM hn
    (sum_nonneg fun _ _ => occupationMean_pos _ _ a.warm.le _ _)
    (a.local_tangent j hl w b _) (local_maximum hl hd (fun x => hm x (mem_univ _)))

end

theorem return_fine {r z : ℝ} (hlarge : 400 ≤ r) (hfit : r ≤ side L) (_hz : 0 < z)
    (hs : 10^12 ≤ z*r^3) (x : Site L) : walk L (r^2) x x ≤ z := by
  have hp : 0 < r := by linarith
  have he : r^3 ≤ volume L := by rw [vol]; exact pow_le_pow_left₀ hp.le hfit 3
  refine (walk_return x hp le_rfl).trans
    ((add_le_add (one_div_le_one_div_of_le (pow_pos hp 3) he) le_rfl).trans ?_)
  rw [← add_div,div_le_iff₀ (pow_pos hp _)]
  linarith only [hs]

theorem fine_cube {r z : ℝ} (hlarge : 400 ≤ r) (hfit : r ≤ side L) (hz : 0 < z)
    (hs : 10^12 ≤ z*r^3) :
    ∃ k : ℕ, 2^k ≤ L+3 ∧ 580 ≤ ((2^k:ℕ):ℝ)^3 * z ∧ ((2^k:ℕ):ℝ) ≤ r/400 := by
  obtain ⟨k,hk,ha⟩ := exists_nat_pow_near (show (1:ℝ) ≤ r/400 by linarith only [hlarge])
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at ha
  refine ⟨k,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)^k ≤ L+3 by linarith only [hk,hlarge,hfit])
  · have hh : r ≤ 800*(2:ℝ)^k := by linarith only [ha]
    push_cast
    linarith only [hs,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlarge] : (0:ℝ) ≤ r) hh 3) hz.le]
  · push_cast
    exact hk

theorem density_step (s : Bulk L N g β h D) {r z : ℝ} (hlarge : 400 ≤ r)
    (hfit : r ≤ side L) (hz : 0 < z) (hs : 10^12 ≤ z*r^3)
    (hid : ((g/D^4)*z)*r^2 = 1) {j : ℕ} {M : ℝ} (hb : 2^17 ≤ β*((g/D^4)*z)) (w : Landscape L)
    (hw : ∀ x, -((g/D^4)*z/10000) ≤ w x)
    (hi : increment j g β w ≤ 1001/1000 * ((g/D^4)*z))
    (hM : ∀ y, occupationMean j g β w y ≤ M) (x : Site L) :
    occupationMean (j+1) g β w x ≤ 10095/10000 * z + M/10^5 := by
  have hu := mul_pos s.compare_coupling.1 hz
  have hp : 0 < β := pos_of_mul_pos_left (by linarith only [hb] : 0 < β*((g/D^4)*z)) hu.le
  have hn := (occupationMean_pos _ _ hp.le _ _).trans (hM x)
  let f := occupationMean (j+1) g β w
  have hd (x : Site L) : (lap L *ᵥ f) x/2 + siteCost (j+1) g β w x ≤
      1003/1000*((g/D^4)*z)*f x + (g/D^4)*z/10^7*(z+M) := by
    have hh := removal_bound s.coupling.le hu w hw (sq_nonneg r) hid.le hb hM hi x
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (return_fine hlarge hfit hz hs x) le_rfl) (div_nonneg hu.le (by norm_num))))
  obtain ⟨k,hk,hm,ht⟩ := fine_cube hlarge hfit hz hs
  have hc := s.cube_cap hz hn hk hm w hd
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  have hv (y) := ha y (mem_univ _)
  have h₀ (y) : 0 ≤ f y := occupationMean_pos _ _ hp.le _ _
  have hd' (y) : (lap L *ᵥ f) y ≤
      2*(1003/1000*((g/D^4)*z)*f a + (g/D^4)*z/10^7*(z+M)) := by
    linarith only [hd y,siteCost_pos (j+1) s.coupling.le hp.le w y,
      mul_le_mul_of_nonneg_left (hv y) hu.le]
  have hh := show 0 < r by linarith only [hlarge]
  have hr : 0 < r^2/1000 := by positivity
  have hq := pointwise_cap (by positivity) hk hr h₀ hv hd' hc a
  apply (hv x).trans
  apply density_arithmetic hz hn
  apply hq.trans
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [mul_div_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
        (show (0:ℝ) ≤ 3 by norm_num))
      (div_nonneg (div_nonneg (h₀ a) hr.le) (by norm_num))) ?_
    exact le_of_eq (by field_simp)
  exact le_of_eq (by
    linear_combination (2/1000 * (1003/1000*f a + (z+M)/10^7)) * hid)

end Bulk

end Dilute
