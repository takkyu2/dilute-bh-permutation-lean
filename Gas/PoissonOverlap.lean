module

public import Gas.ProductGap

/-!
# The limiting distance at positive finite diffusion ratio is strictly less than one
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {k : ℕ} {t : ℝ}

def extraMean (t : ℝ) (n : ℕ) := intensityAt (some t) (n+1) - intensityAt none (n+1)

namespace Modes

abbrev Triple := ℤ × ℤ × ℤ
def energy (z : Triple) := (z.1:ℝ)^2 + (z.2.1:ℝ)^2 + (z.2.2:ℝ)^2
def heat (t : ℝ) (z : Triple) := Real.exp (-4 * Real.pi^2 * t * energy z)

theorem heat_sum (ht : 0 < t) : HasSum (heat t) (theta t) := by
  let c := 4*Real.pi^2*t
  have hp : 0 < c := by have := Real.pi_pos;unfold c;positivity
  have hs := gaussian_sum hp
  have hn : 0 ≤ gaussian c := fun _ => (Real.exp_pos _).le
  have hh := hs.mul_of_nonneg hs hn hn
  have hm : 0 ≤ (fun z : ℤ × ℤ => gaussian c z.1 * gaussian c z.2) :=
    fun z => mul_nonneg (hn _) (hn _)
  have h : Summable (heat t) := (hs.mul_of_nonneg hh hn hm).congr fun z => by
    simp only [heat,energy,gaussian,c,← Real.exp_add];congr 1;ring
  exact h.hasSum

theorem nonzero (z : Triple) (hz : z ≠ 0) : 1 ≤ energy z := by
  have h (i : ℤ) (hi : i ≠ 0) : 1 ≤ (i:ℝ)^2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hi)
  rcases z with ⟨i,j,k⟩
  simp only [energy]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have hk : k ≠ 0 := fun e => hz (by rw [hi,hj,e];rfl)
      linarith [h k hk,sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]
    linarith [h j hj,sq_nonneg (i:ℝ),sq_nonneg (k:ℝ)]
  linarith [h i hi,sq_nonneg (j:ℝ),sq_nonneg (k:ℝ)]

theorem higher (ht : 0 < t) (n : ℕ) :
    theta ((n+1:ℕ)*t) - 1 ≤ Real.exp (-4*Real.pi^2*t)^n * (theta t-1) := by
  have h := hasSum_ite_eq (0:Triple) (1:ℝ)
  have ha := (heat_sum (show 0 < (n+1:ℕ)*t by positivity)).sub h
  have hb := ((heat_sum ht).sub h).mul_left (Real.exp (-4*Real.pi^2*t)^n)
  rw [← ha.tsum_eq,← hb.tsum_eq]
  refine ha.summable.tsum_le_tsum ?_ hb.summable
  intro z
  by_cases hz : z = 0
  · simp [hz,heat,energy]
  simp only [ite_eq_right hz,sub_zero,heat,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,
    Nat.cast_add_one]
  have hpi := Real.pi_pos
  have hp : 0 ≤ 4*Real.pi^2*t*n := by positivity
  linarith only [mul_le_mul_of_nonneg_left (nonzero z hz) hp]

end Modes

theorem extra_nn (ht : 0 < t) (n : ℕ) : 0 ≤ extraMean t n := by
  simp only [extraMean,intensityAt,modeLimit,← sub_div]
  exact div_nonneg (sub_nonneg.mpr (theta_gt_one (by positivity)).le) (by positivity)

theorem extra_summable (ht : 0 < t) : Summable (extraMean t) := by
  have hpi := Real.pi_pos
  have hu : Real.exp (-4*Real.pi^2*t) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 4*Real.pi^2*t := by positivity
    linarith)
  refine Summable.of_nonneg_of_le (extra_nn ht) ?_
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hu).mul_right (theta t-1))
  intro n
  refine le_trans ?_ (Modes.higher ht n)
  simp only [extraMean,intensityAt,modeLimit,← sub_div]
  exact div_le_self (sub_nonneg.mpr (theta_gt_one (by positivity)).le) (by norm_cast;omega)

namespace Modes

theorem single_lower {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (m : ℕ) :
    Real.exp (-(v-u)) * poisson u m ≤ poisson v m := by
  have he : Real.exp (-(v-u)) * Real.exp (-u) = Real.exp (-v) := by
    rw [← Real.exp_add];congr 1;ring
  unfold poisson powers
  rw [mul_left_comm,he]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu h m) (by positivity)) (Real.exp_pos _).le

theorem mean_ge (ht : 0 < t) (i : Fin k) : means none k i ≤ means (some t) k i :=
  sub_nonneg.mp (extra_nn ht i.val)

theorem joint_lower (ht : 0 < t) (m : Counts k) :
    Real.exp (-(∑' n, extraMean t n)) * jointPoisson (means none k) m ≤
      jointPoisson (means (some t) k) m := by
  have h := (extra_summable ht).sum_le_tsum (range k) (fun i _ => extra_nn ht i)
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h))
    (reference_pos m).le).trans ?_
  rw [← sum_neg_distrib,Real.exp_sum,jointPoisson,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
    (poisson_nn (refMeans_nn k i) _)) (fun i _ => ?_)
  exact single_lower (refMeans_nn k i) (mean_ge ht i) (m i)

end Modes


theorem overlap_bound {t : ℝ} (ht : 0 < t) :
    Summable (extraMean t) ∧ 0 < productGap (some t) / 2 ∧
    productGap (some t) / 2 ≤ 1 - Real.exp (-(∑' n, extraMean t n)) ∧
    1 - Real.exp (-(∑' n, extraMean t n)) < 1 := by
  let c := Real.exp (-(∑' n, extraMean t n))
  have hc : c ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (tsum_nonneg (extra_nn ht)))
  refine ⟨extra_summable ht,half_pos (gap_positive ht),?_,
    sub_lt_self _ (Real.exp_pos _)⟩
  rw [div_le_iff₀ zero_lt_two,productGap]
  refine ciSup_le fun k => ?_
  let u := jointPoisson (means none k)
  let v := jointPoisson (means (some t) k)
  have hn (i : Fin k) : 0 ≤ means (some t) k i :=
    (refMeans_nn k i).trans (Modes.mean_ge ht i)
  have hu : HasSum u 1 := joint_sum (refMeans_nn k)
  have hv : HasSum v 1 := joint_sum hn
  have hd := (hv.add hu).sub (hu.mul_left (2*c))
  refine ((gap_summable hn).tsum_le_tsum ?_ hd.summable).trans
    (hd.tsum_eq.trans_le (by unfold c; linarith))
  intro m
  have hm : c*u m ≤ u m := mul_le_of_le_one_left (reference_pos _).le hc
  have hx : c*u m ≤ v m := Modes.joint_lower ht _
  change |v m-u m| ≤ v m+u m-2*c*u m
  exact abs_le.mpr ⟨by linarith only [hx],by linarith only [hm]⟩

end Dilute
