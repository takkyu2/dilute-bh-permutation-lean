module

public import Gas.MarksCover

/-!
# Choosing the determinant barrier at arbitrarily small fixed fractions of the cell load
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {D ε d : ℝ}

theorem Trial.polynomial_tail {b : ℝ} (hb : 0 < b) (hε : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ z in experiments D, C*side z.L^k * Real.exp (-(b*z.loadB)) ≤ ε := by
  filter_upwards [room hb (C/ε) k (D:=D)] with z he
  rw [div_mul_eq_mul_div,div_le_iff₀ hε,mul_comm (Real.exp _)] at he
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact he

theorem Trial.exp_small {b : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ z in experiments D, Real.exp (-(b*z.loadB)) ≤ ε := by
  simpa only [pow_zero,one_mul] using polynomial_tail (D:=D) hb hε 1 0

namespace Brush
open Trial Route

theorem small_risk (p : Brush D) (hε : 0 < ε) : ∀ᶠ z in experiments D,
    ∀ q : Cells z.L, q.Fits D z.h → p.risk z q ≤ ε := by
  filter_upwards [polynomial_tail p.first_pos (half_pos hε) 1 6,
    polynomial_tail p.second_pos (half_pos hε) 1 6] with z h1 h2
  intro q hq
  have hh : volume q.n ^ 2 ≤ 1 * side z.L ^ 6 := by
    rw [one_mul,show 6 = 3*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (volume_pos _).le (hq.count_cells (z.a.d1.trans z.a.h1)) _
  exact (mul_le_mul_of_nonneg_right hh (p.miss_nn z)).trans (by
    rw [miss,mul_add];exact (add_le_add h1 h2).trans_eq (add_halves ε))

theorem small_budget {m : ℝ} (hm : 0 < m) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ z in experiments D, ∀ q : Cells z.L, q.Fits D z.h →
      ∃ r C : ℝ, Budget q.n (m*z.loadB) (d*z.loadB) r C (ε*z.loadB) := by
  let a := min (m/2) (ε^2/(5*d))
  let C := 196*d/m
  have hp : 0 < a := lt_min (by positivity) (by positivity)
  have hc : 0 ≤ C := by unfold C;positivity
  have ha : a ≤ m/2 := min_le_left _ _
  have hv := (le_div_iff₀ (by positivity : 0 < 5*d)).mp (show a ≤ ε^2/(5*d) from min_le_right _ _)
  have ht := polynomial_tail (D:=D) (mul_pos (exponent_pos hc) hp) hp (2*d) 3
  filter_upwards [ht,(Trial.load_grows D).eventually (eventually_ge_atTop (1/a))] with z hb h1
  intro q hq
  have hj := z.Jpos
  rw [div_le_iff₀' hp] at h1
  refine ⟨a*z.loadB,C,h1,mul_lt_mul_of_pos_right (by linarith only [ha,hm]) hj,hc,?_,?_,
    mul_pos hε hj,?_⟩
  · have he : m*C = 196*d := by unfold C;field_simp
    have hl : 98*d ≤ (m-a)*C := by linarith only [he,mul_le_mul_of_nonneg_right ha hc]
    linarith only [mul_le_mul_of_nonneg_right hl hj.le]
  · have hcell := mul_le_mul_of_nonneg_left (hq.count_cells (z.a.d1.trans z.a.h1))
      (show 0 ≤ 2*d by positivity)
    have hh := (mul_le_mul_of_nonneg_right hcell (Real.exp_pos _).le).trans hb
    rw [← mul_assoc (exponent C)]
    linarith only [mul_le_mul_of_nonneg_right hh hj.le]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hd hj).le,
    mul_le_mul_of_nonneg_right hv (sq_nonneg z.loadB)]

end Brush

end Dilute
