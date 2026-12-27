module

public import Gas.Inversion

/-!
# Determination of one count by binomial moments, also for positive weighted laws
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def powers (u : ℝ) (m : ℕ) := u^m/m.factorial
def poisson (u : ℝ) (m : ℕ) := powers u m * Real.exp (-u)

theorem powers_sum (u : ℝ) : HasSum (powers u) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem poisson_sum (u : ℝ) : HasSum (poisson u) 1 := by
  have h := (powers_sum u).mul_right (Real.exp (-u))
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  exact h

theorem poisson_nn {u : ℝ} (hu : 0 ≤ u) (m : ℕ) : 0 ≤ poisson u m := by
  unfold poisson powers
  positivity

theorem powers_ch (m t : ℕ) (u : ℝ) :
    ch (m+t) m * powers u (m+t) = powers u m * powers u t := by
  rw [ch,Nat.cast_choose ℝ (Nat.le_add_right m t),Nat.add_sub_cancel_left,powers,powers,powers,pow_add]
  have := Nat.factorial_pos m
  have := Nat.factorial_pos t
  have := Nat.factorial_pos (m+t)
  field_simp

theorem approximate_limit {x : ℕ → ℝ} {u : ℝ}
    (y d : ℕ → ℕ → ℝ) (v e : ℕ → ℝ)
    (hy : ∀ i, Tendsto (y i) atTop (𝓝 (v i)))
    (hd : ∀ i, Tendsto (d i) atTop (𝓝 (e i)))
    (hv : Tendsto v atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, ∀ᶠ n in atTop, |x n - y i n| ≤ d i n) : Tendsto x atTop (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi,hi'⟩ := ((Metric.tendsto_nhds.mp hv (ε/4) (by positivity)).and
    (he.eventually (eventually_lt_nhds (show 0 < ε/4 by positivity)))).exists
  filter_upwards [h i,Metric.tendsto_nhds.mp (hy i) (ε/4) (by positivity),
    (hd i).eventually (eventually_lt_nhds (show e i < ε/2 by linarith))] with n hn hx hd'
  rw [← Real.dist_eq] at hn
  linarith only [hn,hx,hd',hi,dist_triangle (x n) (y i n) u,
    dist_triangle (y i n) (v i) u]

theorem factorial_atom {X : ℕ → ℝ} {W : ℕ → ℕ → ℝ} {u c : ℝ} (m : ℕ)
    (h : ∀ t, Tendsto (W t) atTop (𝓝 (powers u t * c)))
    (e : ∀ R, ∀ᶠ n in atTop,
      |X n - ∑ t ∈ range R, coefficient m t * W (m+t) n| ≤ ch (m+R) m * W (m+R) n) :
    Tendsto X atTop (𝓝 (poisson u m * c)) := by
  apply approximate_limit
    (fun R n => ∑ t ∈ range R, coefficient m t * W (m+t) n)
    (fun R n => ch (m+R) m * W (m+R) n)
    (fun R => ∑ t ∈ range R, coefficient m t * (powers u (m+t) * c))
    (fun R => ch (m+R) m * (powers u (m+R) * c))
    (fun R => tendsto_finsetSum _ fun t _ => (h _).const_mul _) (fun R => (h _).const_mul _) _ _ e
  · have he (t : ℕ) : coefficient m t * (powers u (m+t) * c) =
        powers u m * powers (-u) t * c := by
      rw [coefficient,← mul_assoc, mul_assoc ((-1:ℝ)^t),powers_ch]
      unfold powers
      rw [neg_pow]
      ring
    simp only [he,← sum_mul,← mul_sum,poisson]
    exact (((powers_sum (-u)).tendsto_sum_nat.const_mul _).mul_const _)
  simp only [← mul_assoc,powers_ch]
  have ht := (powers_sum u).summable.tendsto_atTop_zero
  simpa only [mul_zero,zero_mul] using ((ht.const_mul (powers u m)).mul_const c)

end Dilute
