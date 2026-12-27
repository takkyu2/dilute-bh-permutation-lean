module

public import Gas.PackingHeat
public import Gas.Decongest
public import Gas.TimeTest

/-!
# Aggregate interaction with an arbitrary cloud of stored paths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A K J : ℝ}
def cloudFactor (A J : ℝ) := 10^14*J*Real.exp (A/3)

def externalPrice (b : Bool) (x : z.Point) (w : z.Paths) (I : Finset (Fin z.N)) :=
  ∑ i ∈ I, z.endPrice b x (w i)

theorem price_increasing (b : Bool) (x : z.Point) (w : z.Paths) :
    Monotone (z.externalPrice b x w) := fun _ _ hs =>
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => z.endPrice_nn _ _ _)

theorem inv_spacing (hk : 2 ≤ K) : 1/(z.spacing K)^3 ≤ rho z.L z.N := by
  have hp := z.a.ρ
  have hh : 0 < K := by linarith
  rw [z.spacing_cubed hh.le,one_div,inv_div]
  exact div_le_self hp.le (by linarith)

theorem not_crowded_sparse {I : Finset (Fin z.N)} (X : z.X) {d : ℝ}
    (he : ∀ i ∈ I, ¬crowded X d J (X i)) : Sparse I X d J := by
  intro i hi
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (subset_univ I)))).trans (not_lt.mp (he i hi))

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

variable {I : Finset (Fin z.N)} {X : z.X} {c : z.Point}

theorem cloud_at (hk : 2 ≤ K) (hl : z.spacing K ≤ z.h) (hj : 0 ≤ J)
    (hs : Sparse I X (z.spacing K) J) (hc : ∀ j ∈ I, separation c (X j) ≤ A*z.h)
    (i : z.Tick) (w : z.Path) :
    (∑ j ∈ I, z.price i (X j) w) ≤
      cloudFactor A J * (z.tax i * halo (3*z.h) c (z.reading i w)) := by
  have he := hs.profile hj (z.spacing_min hk) (hl.trans z.a.fits)
    (z.reach_pos i) (a.reach_cap i) hc (z.reading i w)
  have hu := (sum_le_sum (s:=I) fun j _ => a.heat i (X j) (z.reading i w)).trans he
  have hp : 0 ≤ z.g*z.dt/2 := div_nonneg (mul_nonneg z.a.coupling.le z.dt_nn) zero_le_two
  simp only [price,← mul_sum]
  apply (mul_le_mul_of_nonneg_left hu hp).trans
  rw [tax,cloudFactor]
  have hv := halo_pos (3*z.h) c (z.reading i w)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (z.inv_spacing hk) (1/z.reach i^3))
    (show 0 ≤ 10^14*J*Real.exp (A/3) by positivity)) hv.le
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ht hp).trans_eq (by ring))

theorem cloud_one (hk : 2 ≤ K) (hl : z.spacing K ≤ z.h) (hj : 0 ≤ J)
    (hs : Sparse I X (z.spacing K) J) (hc : ∀ j ∈ I, separation c (X j) ≤ A*z.h)
    (b : Bool) (w : z.Path) :
    (∑ j ∈ I, z.endPrice b (X j) w) ≤ cloudFactor A J * z.localTime c w := by
  unfold localTime
  rw [mul_sum]
  apply le_trans _ (sum_le_sum (s:=univ) fun i _ => a.cloud_at hk hl hj hs hc i w)
  rw [Fintype.sum_prod_type]
  unfold endPrice
  rw [sum_comm]
  exact single_le_sum (f:=fun b : Bool => ∑ k : MomentPair z.n, ∑ j ∈ I, z.price (b,k) (X j) w)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => z.price_nn _ _ _)
    (mem_univ b)

theorem cloud_all (hk : 2 ≤ K) (hl : z.spacing K ≤ z.h) (hj : 0 ≤ J)
    (hs : Sparse I X (z.spacing K) J) (hc : ∀ j ∈ I, separation c (X j) ≤ A*z.h)
    (b : Bool) (w : z.Paths) :
    (∑ j ∈ I, z.externalPrice b (X j) w univ) ≤ cloudFactor A J * ∑ i, z.localTime c (w i) := by
  unfold externalPrice
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => a.cloud_one hk hl hj hs hc b (w i)

end Fine

end Trial

end Dilute
