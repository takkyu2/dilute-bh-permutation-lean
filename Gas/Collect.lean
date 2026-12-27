module

public import Gas.Pinned

/-!
# Transfer of the total score with an additive cost bounded independently of matching size
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


def fullScore (J : Fin k → Switch N) (w : Family Ω N) := ∑ i, a.score (J i) univ w
def outScore (J : Fin k → Switch N) (i : Fin k) (w : Family Ω N) :=
  ∑ l ∈ univ.erase i, a.score (J l) (J i).out w

def G (H : ℝ) := R H + 4 * R H^2 * H

theorem G_one (h : 0 < H) : 1 ≤ G H :=
  (R_one h).trans (le_add_of_nonneg_right (by positivity))

theorem rpos (h : 0 < H) : 0 < R H := zero_lt_one.trans_le (R_one h)

variable {J : Fin k → Switch N} (hj : Matching J) (i : Fin k)

include hj in
theorem outer : (J i).external (a.outScore J i) := by
  intro w w' hw
  exact sum_congr rfl fun l hl =>
    a.avoid_score (J i) (J l) (hj i l (mem_erase.mp hl).1.symm) _ _ hw

theorem out_bound (w : Family Ω N) : |a.outScore J i w| ≤ (k:ℝ) * R H := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
    a.score_bound (J l) (J i).out w).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp)) (rpos a.hp).le

include hj in
theorem full_diff (w : Family Ω N) :
    |a.fullScore J w - a.outScore J i w| ≤ G H * (1 + a.excess w) := by
  unfold fullScore outScore
  rw [← add_sum_erase _ _ (mem_univ i),add_sub_assoc,← sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (a.score_bound _ _ _)
    ((abs_sum_le_sum_abs _ _).trans (a.stable hj i w))).trans ?_)
  have h := a.nn w
  have hr := rpos a.hp
  unfold G
  linarith only [mul_nonneg hr.le h,mul_le_mul_of_nonneg_left (a.large)
    (mul_nonneg (sq_nonneg (R H)) h),mul_nonneg (sq_nonneg (R H)) h]

variable {D : Raw L N} (d : Tail D) (π : Perm N)
include hj d

theorem ratio_error :
    pinned S D π (fun w => a.ratio (J i) univ w * a.outScore J i w) ≤
      pinned S D π (fun w => a.ratio (J i) univ w * a.fullScore J w) +
      R H * G H * (twisted (S.matrix N * D) π + pinned S D π a.excess) := by
  rw [← pinned.one,← pinned.add,← pinned.scale,← pinned.add]
  apply d.mono
  intro w
  rw [← sub_le_iff_le_add',← mul_sub,mul_assoc (R H)]
  exact (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by rw [abs_sub_comm];exact a.full_diff hj i w))
    (a.rat_nonneg (J i) _ _ univ w)).trans (mul_le_mul_of_nonneg_right
      (a.rat_bound _ _ _ _ _) (mul_nonneg (zero_le_one.trans (G_one a.hp))
        (add_nonneg zero_le_one (a.nn _))))

theorem accept_error :
    pinned S D π (a.fullScore J) ≤
      pinned S D π (fun w => a.accept (J i) w * a.outScore J i w) +
      G H * (twisted (S.matrix N * D) π + pinned S D π a.excess) +
      k * R H * pinned S D π a.excess := by
  rw [← pinned.one,← pinned.add,← pinned.scale,← pinned.scale,← pinned.add,← pinned.add]
  apply d.mono
  intro w
  have h := (abs_le.mp (a.full_diff hj i w)).2
  have he := a.reject (J i) w
  have hr := rpos a.hp
  have ha := mul_le_mul (abs_le.mp (a.out_bound (J := J) i w)).2 he.2 he.1
    (show 0 ≤ (k:ℝ) * R H by positivity)
  linarith only [h,ha]

theorem compare_score :
    pinned S D (π*(J i).flip) (a.fullScore J) ≤
      pinned S D π (fun w => a.ratio (J i) univ w * a.fullScore J w) +
      R H * G H * (twisted (S.matrix N * D) π + pinned S D π a.excess) +
      G H * (twisted (S.matrix N * D) (π*(J i).flip) + pinned S D (π*(J i).flip) a.excess) +
      k * R H * pinned S D (π*(J i).flip) a.excess := by
  have h := a.accept_error hj i d (π*(J i).flip)
  rw [← a.transfer d π (J i) _ (a.outer hj i)] at h
  exact h.trans (by gcongr; exact a.ratio_error hj i d π)

omit hj in
theorem square (J : Fin k → Switch N) :
    (∑ i, pinned S D π (fun w => a.ratio (J i) univ w * a.fullScore J w)) ≤
      k * pinned S D π (a.fullScore J) := by
  rw [← pinned.sum,← pinned.scale]
  apply d.mono
  intro w
  rw [← sum_mul,← sub_nonneg,← sub_mul]
  have h : (k:ℝ) - ∑ i, a.ratio (J i) univ w = a.fullScore J w := by
    simp [fullScore,score,sum_sub_distrib]
  rw [h]
  exact mul_self_nonneg _

end Control

end Dilute
