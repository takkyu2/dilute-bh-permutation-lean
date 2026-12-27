module

public import Gas.Omit

/-!
# Summable dependence of the clipped ratios on two exterior paths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def Matching (J : Fin k → Switch N) : Prop := ∀ i j, i ≠ j → (J i).avoids (J j)

theorem Matching.bound {J : Fin k → Switch N} (hj : Matching J)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ l, (f (J l).i + f (J l).j) ≤ 2 * ∑ i, f i := by
  have hh (t : Fin k → Fin N) (ht : Function.Injective t) :
      (∑ i, f (t i)) ≤ ∑ i, f i := by
    rw [← sum_image (f := f) (ht.injOn)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _
  rw [sum_add_distrib,two_mul]
  exact add_le_add (hh _ (fun i j h => by
    by_contra hn; exact ((J i).outside.mp (hj i j hn).1).1 h.symm))
    (hh _ (fun i j h => by
    by_contra hn; exact ((J i).outside.mp (hj i j hn).2).2 h.symm))

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


theorem clipped {x y v z e : ℝ} (h : 0 < H) (hx : 0 ≤ x)
    (hx' : 0 ≤ v - x) (hy' : 0 ≤ z - y) (hv : v - x ≤ H^2 * e)
    (hz : z - y ≤ H^2 * e) (he : 0 ≤ e) (hr : v / max (floorWeight H) z ≤ R H) :
    |x / max (floorWeight H) y - v / max (floorWeight H) z| ≤ R H ^ 2 * e := by
  let u := max (floorWeight H) y
  let t := max (floorWeight H) z
  let r := v/t
  have hu : floorWeight H ≤ u := le_max_left _ _
  have up := (floor_pos h).trans_le hu
  have ut : u ≤ t := max_le_max le_rfl (sub_nonneg.mp hy')
  have ht : t ≤ u + H^2 * e := by
    exact max_le (hu.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he)))
      (by linarith only [hz,show y ≤ u from le_max_right _ _])
  have hp : 0 ≤ r := div_nonneg (hx.trans (sub_nonneg.mp hx')) (up.trans_le ut).le
  have eq : r*t = v := div_mul_cancel₀ v (up.trans_le ut).ne'
  have hk : H^2 * e ≤ R H * e * u := by
    have hh : H^2 / floorWeight H ≤ R H := le_add_of_nonneg_left zero_le_one
    have hb := ((div_le_iff₀ (floor_pos h)).mp hh).trans
      (mul_le_mul_of_nonneg_left hu (zero_le_one.trans (R_one h)))
    linarith only [mul_le_mul_of_nonneg_right hb he]
  have hh : r * (H^2 * e) ≤ R H ^ 2 * e * u := by
    exact (mul_le_mul hr hk (mul_nonneg (sq_nonneg _) he) (zero_le_one.trans (R_one h))).trans_eq
      (by ring)
  rw [abs_sub_le_iff]
  change x/u-r ≤ _ ∧ r-x/u ≤ _
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ up]
    linarith only [eq,hx',hh,mul_le_mul_of_nonneg_left ht hp]
  rw [sub_le_comm,le_div_iff₀ up]
  have hb : R H * e ≤ R H^2 * e := by
    gcongr;exact le_self_pow₀ (R_one h) (by decide)
  linarith only [eq,hv,hk,mul_le_mul_of_nonneg_right hb up.le,
    mul_le_mul_of_nonneg_left ut hp]

theorem score_diff {q : Switch N} (hs : s.avoids q) (w : Family Ω N) :
    |a.score s univ w - a.score s q.out w| ≤
      R H ^ 2 * a.contactPay s (S.start w) (S.finish w) q w := by
  have hx := a.panel_diff s (S.start w) (S.finish w ∘ s.flip) hs w
  have hy := a.panel_diff s (S.start w) (S.finish w) hs w
  rw [a.contact_flip] at hx
  rw [score,score,sub_sub_sub_cancel_left,abs_sub_comm]
  exact clipped a.hp (a.panel_nn _ _ _ _ _) hx.1 hy.1 hx.2 hy.2 (a.contact_nn _ _ _ _ _)
    (a.rat_bound _ _ _ _ _)

variable {J : Fin k → Switch N}

theorem matching_duo (hj : Matching J) (w : Family Ω N) (u : Ω) :
    (∑ l, a.duo (J l) (S.start w) (S.finish w) u) ≤ 2 * (H + a.excess w) :=
  (hj.bound (fun i => a.toll (S.src (w i)) (S.dst (w i)) u)
    (fun _ => a.nonneg _ _ _)).trans (mul_le_mul_of_nonneg_left (a.col w u) zero_le_two)

theorem stable (hj : Matching J) (i : Fin k) (w : Family Ω N) :
    (∑ l ∈ univ.erase i, |a.score (J l) univ w - a.score (J l) (J i).out w|) ≤
      4 * R H^2 * (H + a.excess w) := by
  refine (sum_le_sum fun l hl => a.score_diff (J l) (hj l i (mem_erase.mp hl).1) w).trans ?_
  rw [← mul_sum]
  have h : (∑ l ∈ univ.erase i, a.contactPay (J l) (S.start w) (S.finish w) (J i) w) ≤
      4 * (H + a.excess w) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      a.contact_nn _ _ _ _ w).trans ?_
    simp only [contactPay,sum_add_distrib]
    exact (add_le_add (a.matching_duo hj w _) (a.matching_duo hj w _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end Control

end Dilute
