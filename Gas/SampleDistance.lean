module

public import Gas.SampleDust

/-!
# An explicit ℓ¹ approximation by the empirical tag partition
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}

theorem deviation {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < δ) {A : Prop} (ha : x ≤ δ → A) :
    |x-y| ≤ 2 * (flag A * x + δ*x + (δ^2)⁻¹*(x-y)^2) + (y-x) := by
  have hn := mul_nonneg (flag_nn A) hx
  have hv := mul_nonneg hd.le hx
  have he : 0 ≤ (δ^2)⁻¹*(x-y)^2 := by positivity
  have hb : x-y ≤ flag A * x + δ*x + (δ^2)⁻¹*(x-y)^2 := by
    by_cases h : x ≤ δ
    · rw [show flag A = 1 by simp [flag,ha h],one_mul]
      linarith only [hy,hv,he]
    by_cases h' : x-y ≤ δ*x
    · linarith only [h',hn,he]
    have hq : δ^2 ≤ x-y := by
      rw [sq]; exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) hd.le).trans (le_of_not_ge h')
    have ht : x-y ≤ (δ^2)⁻¹*(x-y)^2 := by
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity),sq (x-y)]
      exact mul_le_mul_of_nonneg_left hq ((sq_nonneg δ).trans hq)
    exact ht.trans (le_add_of_nonneg_left (add_nonneg hn hv))
  rw [abs_le]
  constructor <;> linarith only [hb,hn,hv,he]

def distance (e : Fin k ↪ Fin N) (π : Perm N) :=
  dist (fractions N (profile π)) (fractions k (profile (restrictTo e π)))

theorem distance_bound (e : Fin k ↪ Fin N) (π : Perm N) (hk : 0 < k) (hn : 0 < N) (hd : 0 < δ) :
    distance e π ≤ 2 * (short ⌊δ*k⌋₊ (restrictTo e π) + δ + (δ^2)⁻¹*squareError e π) := by
  let x := orbit π ∘ e
  let y := orbit π
  have hh (v) := deviation (share_nn x v) (share_nn y v) hd (A:=number x v ≤ ⌊δ*k⌋₊)
    (fun h => Nat.le_floor (by
      rw [share,← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hk)] at h;exact h))
  apply (sorted_distance e π).trans
  apply (sum_le_sum (s:=univ) fun v _ => hh v).trans
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,total x hk,total y hn,sub_self,add_zero,
    mul_one]
  rw [(sample_words e π).short_eq]
  exact le_rfl

theorem mean_distance {p : Law (Perm N)} (hp : Central p.pm)
    (e : Fin k ↪ Fin N) (hk : 0 < k) (hn : 0 < N) (hd : 0 < δ) (hu : δ ≤ 1) :
    p.avg (distance e) ≤ 2 * (δ + 2*tv (deletedLaw p.pm e) (equally k) + δ +
      (δ^2)⁻¹ * (k:ℝ)⁻¹) := by
  apply (p.mono (fun π => distance_bound e π hk hn hd)).trans
  rw [Law.smul,Law.add,Law.add,Law.const,Law.smul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (avg_short p e hk hd hu) le_rfl)
    (mul_le_mul_of_nonneg_left (variance hp e hk hn) (by positivity))) zero_le_two

end Sample

end Dilute
