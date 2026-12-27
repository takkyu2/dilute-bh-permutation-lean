module

public import Gas.Run

/-!
# Convergence of every mixed binomial moment from the microscopic law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def monomial (b : Option ℝ) (v : Counts k) :=
  ∏ i, (intensityAt b (lengthOf i)) ^ v i / (v i).factorial

def namedMoment (r : Run) (n : ℕ) (v : Counts k) :=
  E (r.N n) (fun M => binomial v (counts k M) * r.F n M)

theorem bag_weight (v : Counts k) :
    weight (bag v) = ∏ i, (((lengthOf i:ℝ) ^ v i) * ((v i).factorial:ℝ))⁻¹ := by
  rw [weight,bag_size]
  simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,prod_inv_distrib]

theorem monomial_factor (b : Option ℝ) (v : Counts k) :
    monomial b v = weight (bag v) * ∏ i, modeLimit b (lengthOf i) ^ v i := by
  rw [bag_weight,← prod_mul_distrib]
  unfold monomial intensityAt
  exact prod_congr rfl fun i _ => by rw [div_pow];simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem moment_eval (r : Run) (n : ℕ) (h : Central (r.distribution n))
    (v : Counts k) (hk : (bag v).sum ≤ r.N n) {σ : Perm (bag v).sum} (hs : profile σ = bag v) :
    namedMoment r n v = weight (bag v) * named (r.distribution n) (slotsOf hk) σ :=
  h.binomial v hk (slotsOf hk) σ hs

variable {D : ℝ} {r : Run} {b : Option ℝ} {t : ℝ}
namespace Dilution
variable (a : Dilution r D)
include a

theorem bounded_moment (h : AsRatio r (some t)) (v : Counts k) :
    Tendsto (fun n => namedMoment r n v - weight (bag v) * freeFactor (r.L n) (r.β n) (bag v))
      atTop (𝓝 0) := by
  change 0 < t ∧ Tendsto r.ratio atTop (𝓝 t) at h
  let U := max D (t+1)
  have hu : D ≤ U := le_max_left _ _
  have hd : 1 ≤ U := le_trans (by linarith [a.big]) hu
  have ht : t < U := (lt_add_one _).trans_le (le_max_right _ _)
  have hw := weight_pos (bag_positive v)
  obtain ⟨σ,hs⟩ := representative (bag_class v)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n₀,hn⟩ := closed_limit (bag v).sum hd (div_pos (half_pos he) hw)
  filter_upwards [(a.larger hu).scale,a.central,h.2.eventually (eventually_lt_nhds ht),
    a.side_limit.eventually (eventually_ge_atTop (2*U^4)),
    a.number.eventually (eventually_ge_atTop (bag v).sum),
    a.number.eventually (eventually_ge_atTop n₀)] with n g hc hb hl hk hn'
  have hh := hn (slotsOf hk) g hl
    ((div_le_iff₀ (pow_pos (side_pos _) 2)).mp hb.le) hn' σ
  rw [free_factor _ g.warm,hs] at hh
  rw [Real.dist_eq,sub_zero,moment_eval r n hc v hk hs,← mul_sub,abs_mul,abs_of_pos hw]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hh hw.le).trans_eq
    (mul_div_cancel₀ _ hw.ne')) (half_lt_self he)

theorem cold_moment (h : AsRatio r none) (v : Counts k) :
    Tendsto (fun n => namedMoment r n v) atTop (𝓝 (weight (bag v))) := by
  change Tendsto r.ratio atTop atTop at h
  have hw := weight_pos (bag_positive v)
  obtain ⟨σ,hs⟩ := representative (bag_class v)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,B,hj⟩ := cold_limit (bag v).sum D (div_pos (half_pos he) hw)
  filter_upwards [a.scale,a.population,a.central,h.eventually (eventually_ge_atTop (j:ℝ)),
    a.side_limit.eventually (eventually_ge_atTop B),
    a.number.eventually (eventually_ge_atTop (bag v).sum)] with n g hρ hc hb hl hk
  have hh := hj (slotsOf hk) g hρ hk hl
    ((le_div_iff₀ (pow_pos (side_pos _) 2)).mp hb) σ
  rw [Real.dist_eq,moment_eval r n hc v hk hs,← mul_sub_one,abs_mul,abs_of_pos hw]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hh hw.le).trans_eq
    (mul_div_cancel₀ _ hw.ne')) (half_lt_self he)

theorem moments (h : AsRatio r b) (v : Counts k) :
    Tendsto (fun n => namedMoment r n v) atTop (𝓝 (monomial b v)) := by
  rw [monomial_factor]
  cases b with
  | none =>
    simpa only [modeLimit,one_pow,prod_const_one,mul_one] using a.cold_moment h v
  | some t =>
    have hu := (tendsto_finsetProd (univ : Finset (Fin k)) fun i _ =>
      (a.finite_trace h (lengthOf i) (length_pos i)).pow (v i)).const_mul (weight (bag v))
    simpa only [free_bag,modeLimit,sub_add_cancel,zero_add] using (a.bounded_moment h v).add hu

end Dilution

end Dilute
