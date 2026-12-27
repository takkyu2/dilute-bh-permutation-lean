module

public import Gas.Reweight

/-!
# The distance to uniformity in terms of the short-count laws
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def countGap (b : Option ℝ) (k : ℕ) (m : Counts k) :=
  |jointPoisson (means b k) m - jointPoisson (means none k) m|

/-- Twice the supremal total variation over finite initial count vectors. -/
def productGap (b : Option ℝ) := ⨆ k : ℕ, ∑' m, countGap b k m

theorem refMeans_nn (k : ℕ) : ∀ i, 0 ≤ means none k i :=
  fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem gap_nn (b : Option ℝ) (k : ℕ) (m : Counts k) : 0 ≤ countGap b k m := abs_nonneg _

variable {b : Option ℝ} {r : Run}

theorem gap_majorant (h : ∀ i, 0 ≤ means b k i) (m : Counts k) :
    countGap b k m ≤ jointPoisson (means b k) m + jointPoisson (means none k) m := by
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (joint_nn h _),abs_of_pos (reference_pos _) ])

theorem gap_summable (h : ∀ i, 0 ≤ means b k i) : Summable (countGap b k) :=
  Summable.of_nonneg_of_le (gap_nn _ _) (gap_majorant h)
    ((joint_sum h).summable.add (joint_sum (refMeans_nn k)).summable)

theorem gap_bdd (h : ∀ k, ∀ i, 0 ≤ means b k i) :
    BddAbove (Set.range fun k => ∑' m, countGap b k m) := by
  refine ⟨1+1,?_⟩
  rintro _ ⟨k,rfl⟩
  have hs := (joint_sum (h k)).add (joint_sum (refMeans_nn k))
  exact ((gap_summable (h k)).tsum_le_tsum (gap_majorant (h k)) hs.summable).trans_eq hs.tsum_eq

theorem gap_partial (h : AsRatio r b) (S : Finset (Counts k)) :
    ∑ m ∈ S, countGap b k m ≤ productGap b :=
  ((gap_summable (h.nn k)).sum_le_tsum S (fun _ _ => abs_nonneg _)).trans
    (le_ciSup (gap_bdd h.nn) k)

theorem gap_below (h : AsRatio r b) {x : ℝ} (hx : x < productGap b) :
    ∃ k : ℕ, ∃ S : Finset (Counts k), x < ∑ m ∈ S, countGap b k m := by
  obtain ⟨k,hk⟩ := exists_lt_of_lt_ciSup hx
  have ht : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, countGap b k m)
      atTop (𝓝 (∑' m, countGap b k m)) := (gap_summable (h.nn k)).hasSum
  exact ⟨k,(ht.eventually (eventually_gt_nhds hk)).exists⟩

theorem gap_infinity : productGap none = 0 := by simp [productGap,countGap]

theorem theta_gt_one {t : ℝ} (ht : 0 < t) : 1 < theta t := by
  rw [theta_product ht]
  apply one_lt_pow₀ _ (by decide)
  let c := 4*Real.pi^2*t
  have hc : 0 < c := by have := Real.pi_pos;unfold c;positivity
  refine lt_of_lt_of_le ?_ ((gaussian_sum hc).sum_le_tsum {0,1}
    (fun _ _ => (Real.exp_pos _).le))
  simp [gaussian,Real.exp_pos]

theorem gap_positive {t : ℝ} (ht : 0 < t) : 0 < productGap (some t) := by
  have hn (k : ℕ) (i : Fin k) : 0 ≤ means (some t) k i := by
    have := length_pos i
    exact div_nonneg (theta_pos (by positivity)).le (Nat.cast_nonneg _)
  let m : Counts 1 := fun _ => 0
  have he : 0 < countGap (some t) 1 m := by
    unfold countGap
    apply abs_pos.mpr
    apply ne_of_lt
    simpa [jointPoisson,means,intensityAt,modeLimit,lengthOf,poisson,powers,m] using
      Real.exp_lt_exp.mpr (neg_lt_neg (theta_gt_one ht))
  exact lt_of_lt_of_le he (((gap_summable (hn 1)).le_tsum m (fun _ _ => abs_nonneg _)).trans
    (le_ciSup (gap_bdd hn) 1))

end Dilute
