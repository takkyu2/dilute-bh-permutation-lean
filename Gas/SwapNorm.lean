module

public import Gas.ShortTag
public import Gas.TagMix

/-!
# An ℓ¹ bound for the effect of one transposition
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {A δ : ℝ} {p b : Perm N → ℝ}

def swapCharge (p b : Perm N → ℝ) (A : ℝ) (m : ℕ) (s : Switch N) (π : Perm N) :=
  A/m*p π + A*b π + (A+1)*(p π*smallAt m s.i π + p π*smallAt m s.j π)

def swapError (A δ : ℝ) (m N : ℕ) :=
  2*(A/m + A*δ + (A+1)*(2*(m*(2*A+N*δ)/N)))

namespace Regular
variable (h : Regular p b A δ)
include h

theorem charge_bound (s : Switch N) (π : Perm N) (hk : 0 < k) (hd : ¬π.SameCycle s.i s.j) :
    |p (π*s.flip) - p π| ≤ swapCharge p b A k s π + swapCharge p b A k s (π*s.flip) := by
  have ha := zero_lt_one.trans_le h.one
  have hx (τ : Perm N) : 0 ≤ (A+1)*(p τ*smallAt k s.i τ + p τ*smallAt k s.j τ) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (h.positive _) (smallAt_nn _ _ _))
      (mul_nonneg (h.positive _) (smallAt_nn _ _ _)))
  unfold swapCharge
  by_cases hl : k ≤ len π s.i ∧ k ≤ len π s.j
  · obtain ⟨J,hJ,hf⟩ := aligned_pair hd hl.1 hl.2 hk
    have hs := h.slope hJ ⟨0,hk⟩
    rw [show (J ⟨0,hk⟩).flip = s.flip from hf] at hs
    have he := (le_div_iff₀' (Nat.cast_pos (α := ℝ) |>.mpr hk)).mpr hs
    refine he.trans ?_
    rw [add_div,mul_assoc (k:ℝ) A,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk).ne',
      div_eq_mul_inv]
    simp only [div_eq_mul_inv]
    linarith only [hx π,hx (π*s.flip)]
  have ht : p π ≤ p π * smallAt k s.i π + p π * smallAt k s.j π := by
    push Not at hl
    have h1 := h.positive π
    unfold smallAt
    split <;> split <;> first | linarith | omega
  have hb : b (π*s.flip) ≤ A*b (π*s.flip) := le_mul_of_one_le_left (h.nn _) h.one
  have h1 (τ) := mul_nonneg (div_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)) (h.positive τ)
  have he := (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (h.positive _), abs_of_nonneg (h.positive _)] :
    |p (π*s.flip)| + |p π| = p (π*s.flip) + p π)
  linarith only [he,hb,h.step π s,hx (π*s.flip),h1 π,h1 (π*s.flip),
    mul_nonneg ha.le (h.nn π),mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A+1)]

theorem swap_bound (s : Switch N) (π : Perm N) (hk : 0 < k) :
    |p (π*s.flip) - p π| ≤ swapCharge p b A k s π + swapCharge p b A k s (π*s.flip) := by
  by_cases h' : π.SameCycle s.i s.j
  · have ht := h.charge_bound s (π*s.flip) hk (split_cycle h' s.ne)
    rw [mul_assoc,Switch.twice,mul_one,abs_sub_comm,add_comm] at ht
    exact ht
  exact h.charge_bound _ _ hk h'

theorem swap_total (hp : ∑ π, p π = 1) (s : Switch N) (hk : 0 < k) (hn : k+k ≤ N) :
    (∑ π, |p (π*s.flip) - p π|) ≤ swapError A δ k N := by
  refine (sum_le_sum fun π _ => h.swap_bound s π hk).trans ?_
  rw [sum_add_distrib,show (∑ π, swapCharge p b A k s (π*s.flip)) =
    ∑ π, swapCharge p b A k s π from Equiv.sum_comp (Equiv.mulRight s.flip) _,← two_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  unfold swapCharge
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,hp,mul_one,two_mul]
  have ha := zero_lt_one.trans_le h.one
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h.small ha.le) _)
    (mul_le_mul_of_nonneg_left (add_le_add (h.smallAt_le hp _ hn) (h.smallAt_le hp _ hn))
      (by positivity))

end Regular

end Dilute
