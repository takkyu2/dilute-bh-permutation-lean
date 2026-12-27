module

public import Gas.Collect

/-!
# Inverse length comparison from the positivity of one square
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


def value (H : ℝ) := R H * G H + G H + R H + 1

theorem value_one (h : 0 < H) : 1 ≤ value H := by
  have := rpos h
  have := zero_lt_one.trans_le (G_one h)
  unfold value
  exact le_add_of_nonneg_left (by positivity)

theorem scalar_slope {p b q c t : ℝ} (hh : 0 < H) (ht : 1 ≤ t)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (h : t*(q-p) ≤ t*(p-q+c) + R H * G H * (p+b) + G H * (q+c) + t*R H*c) :
    t*(q-p) ≤ value H*(p+q) + t*value H*(b+c) := by
  have hr := rpos hh
  have hg := zero_lt_one.trans_le (G_one hh)
  have h1 : R H * G H ≤ value H := by unfold value; linarith
  have h2 : G H ≤ value H := by unfold value; nlinarith
  have h4 : value H ≤ t*value H := le_mul_of_one_le_left
    (zero_le_one.trans (value_one hh)) ht
  have h5 : G H + (1+R H) ≤ value H := by unfold value; nlinarith
  have h6 : G H ≤ t*G H := le_mul_of_one_le_left hg.le ht
  have h7 : 0 ≤ value H*(p+q) + t*value H*(b+c) := by
    have := zero_lt_one.trans_le (value_one hh)
    have := zero_lt_one.trans_le ht
    positivity
  linarith only [h,h7,mul_le_mul_of_nonneg_right h1 hp,mul_le_mul_of_nonneg_right h2 hq,
    mul_le_mul_of_nonneg_right (h1.trans h4) hb,mul_le_mul_of_nonneg_right h6 hc,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (zero_le_one.trans ht)) hc]

variable {J : Fin k → Switch N} {D : Raw L N} (d : Tail D) (π σ : Perm N)
include d

theorem full_low {q : ℝ} (h : ∀ i, twisted (S.matrix N * D) (π*(J i).flip) = q) :
    k * (twisted (S.matrix N * D) π - q) ≤ pinned S D π (a.fullScore J) := by
  have h' := sum_le_sum (s := univ) fun i _ => a.score_low d π (J i)
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  unfold fullScore
  rw [pinned.sum]
  exact h'

theorem full_high {q c : ℝ} (h : ∀ i, twisted (S.matrix N * D) (π*(J i).flip) = q)
    (hb : ∀ i, pinned S D (π*(J i).flip) a.excess = c) :
    pinned S D π (a.fullScore J) ≤ k * (twisted (S.matrix N * D) π - q + c) := by
  have h' := sum_le_sum (s := univ) fun i _ => a.score_high d π (J i)
  simp only [h,hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  unfold fullScore
  rw [pinned.sum]
  exact h'

theorem slope (hk : 0 < k) (hj : Matching J)
    (h : ∀ i, twisted (S.matrix N * D) (π*(J i).flip) = twisted (S.matrix N * D) σ)
    (hb : ∀ i, pinned S D (π*(J i).flip) a.excess = pinned S D σ a.excess)
    (he : ∀ i j, twisted (S.matrix N * D) (π*(J i).flip*(J j).flip) =
      twisted (S.matrix N * D) π) :
    k * (twisted (S.matrix N * D) σ - twisted (S.matrix N * D) π) ≤
      value H * (twisted (S.matrix N * D) π + twisted (S.matrix N * D) σ) +
      k * value H * (pinned S D π a.excess + pinned S D σ a.excess) := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' := zero_lt_one.trans_le ht
  apply scalar_slope a.hp ht (d.mass_nn _ _) (d.nonneg _ a.nn) (d.mass_nn _ _) (d.nonneg _ a.nn)
  have h1 := sum_le_sum (s := univ) fun i _ =>
    (a.full_low d (π*(J i).flip) (J := J) (he i)).trans (a.compare_score hj i d π)
  simp only [h,hb,sum_const,sum_add_distrib,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  apply le_of_mul_le_mul_left _ ht'
  have h2 := (a.square d π J).trans
    (mul_le_mul_of_nonneg_left (a.full_high d π (J := J) h hb) ht'.le)
  linarith only [h1,h2]

end Control

end Dilute
