module

public import Gas.Attenuate

/-!
# Swap contraction with no upper bound on the number of diffusion times
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n m j : ℕ} {D g t β : ℝ}

def cooling (D : ℝ) (m : ℕ) := Control.rate (ceiling D m)

theorem cooling_range (D : ℝ) (m : ℕ) : 0 ≤ cooling D m ∧ cooling D m < 1 :=
  Control.rate_range (zero_lt_two.trans_le (ceiling_ge D m))

theorem Span.cool (a : Span L n t D) (r : Regime L N g β D)
    (h : Dominated (micro L N g t ^ k) g β)
    (m j : ℕ) (h1 : n+n ≤ k) (hj : j*(n+n) ≤ k) (s : Switch N) :
    violation s (cooling D m ^ j) (twisted (micro L N g t ^ k)) ≤
      j * (2 * (totalMass L N g β * (lossFactor D / side L^m))) := by
  have ht : Tail (micro L N g t) :=
    ⟨micro_relabel g t,(micro_sub r.repulsive a.pos.le).pos⟩
  refine (violation_blocks s ht (cooling_range D m).1 (cooling_range D m).2.le hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hD : Dominated (micro L N g t ^ (n+n+(k-(n+n)))) g β := by
    rwa [Nat.add_sub_of_le h1]
  have he := (a.control r m).cut_swing s (ht.pow (k-(n+n)))
  rw [two_matrix] at he
  exact he.trans (mul_le_mul_of_nonneg_left (a.cut_bad r hD m) zero_le_two)

theorem steps_multiple (ht : 0 < t) (hb : j*(2*t) ≤ β) (hn : 0 < n) :
    j*(n+n) ≤ steps t β n := by
  have hp : 0 < clock t n := div_pos ht (Nat.cast_pos.mpr hn)
  apply Nat.le_floor
  rw [le_div_iff₀ hp,Nat.cast_mul,Nat.cast_add,mul_assoc,add_mul,clock,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',← two_mul]
  exact hb

theorem violation_limit {p : Perm N → ℝ} {P : ℕ → Perm N → ℝ}
    (h : ∀ π, Tendsto (fun n => P n π) atTop (𝓝 (p π))) (s : Switch N) (q : ℝ) :
    Tendsto (fun n => violation s q (P n)) atTop (𝓝 (violation s q p)) := by
  refine tendsto_finsetSum univ fun π _ => ?_
  exact tendsto_const_nhds.max ((((h π).sub (h _)).abs).sub (((h π).add (h _)).const_mul q))

theorem Regime.cool (r : Regime L N g β D) (hl : 2*D^4 ≤ side L) (m j : ℕ)
    (hj : j * (2*window L D) ≤ β) (s : Switch N) :
    violation s (cooling D m ^ j) (law L N g β) ≤ 2*j*lossFactor D / side L^m := by
  let v := window L D
  have hv := window_pos L r.pos
  have h (π : Perm N) : Tendsto (fun n => twisted (approx L N g v β n) π) atTop
      (𝓝 (mass L g β π)) := by
    rw [mass_eq]
    exact tendsto_finsetSum univ fun X _ => approx_lim L N r.repulsive hv r.warm X (X ∘ π)
  have he : violation s (cooling D m ^ j) (mass L g β (N := N)) ≤
      j * (2 * (totalMass L N g β * (lossFactor D / side L^m))) := by
    apply le_of_tendsto (violation_limit h s _)
    filter_upwards [span_eventual r.big hl,approx_dom L N r.repulsive hv r.warm,
      eventually_gt_atTop 0] with n a hd hn
    exact a.cool r hd m j (steps_ge hv r.fit hn) (steps_multiple hv hj hn) s
  have hp := norm_pos L N g β
  simp only [violation,law,div_eq_inv_mul,swing.scale _ _ _ (inv_pos.mpr hp).le,← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr hp).le).trans_eq ?_
  have := side_pos L
  field_simp

end Dilute
