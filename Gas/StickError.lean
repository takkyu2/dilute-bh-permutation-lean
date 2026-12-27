module

public import Gas.FirstStick
public import Gas.SizeBias

/-!
# Uniform stick approximation with remaining mass and rounding errors
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem residual_sum (n : ℕ) :
    ∑ j ∈ Icc 1 n, ((n-j:ℕ):ℝ) ≤ (n:ℝ)*n/2 := by
  rw [sum_begin_one]
  have he : (∑ j ∈ range n, ((n-(j+1):ℕ):ℝ)) = ∑ j ∈ range n, (j:ℝ) := by
    conv_rhs => rw [← sum_range_reflect _ n]
    exact sum_congr rfl fun j _ => by rw [show n-(j+1)=n-1-j by omega]
  rw [he]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [← Nat.cast_sum]
  exact_mod_cast (sum_range_id_mul_two n).le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

def cutError (C a : ℝ) (k n : ℕ) := C * a * (n * (1/2:ℝ)^k + 2*k)

theorem cutError_step {C a : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (k n : ℕ) :
    (∑ j ∈ Icc 1 n, (cutError C a k (n-j) + C * (2*a))) ≤ n * cutError C a (k+1) n := by
  unfold cutError
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,sum_const,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  have h := mul_le_mul_of_nonneg_left (residual_sum n)
    (show 0 ≤ C*a*(1/2:ℝ)^k by positivity)
  rw [pow_succ]
  linarith only [h]

def cycleMean (f : Masses → ℝ) (M : Pieces) (n : ℕ) (a : ℝ) :=
  E n (fun U => f (sortMass (M + lengths a U)))

theorem E_close {n : ℕ} {f g : Shape → ℝ} {c : ℝ}
    (h : ∀ U ∈ classes n, |f U - g U| ≤ c) : |E n f - E n g| ≤ c := by
  rw [← E_sub]
  exact (E_abs _ _).trans ((E_mono h).trans_eq (E_const n c))

variable {f : Masses → ℝ} {C a : ℝ} {M : Pieces} (hf : UnitTest f C)
include hf

theorem skipped (hm : Valid M) (ha : 0 ≤ a) (n : ℕ) :
    |cycleMean f M n a - f (sortMass M)| ≤ C*a*n := by
  conv_lhs => rhs;rw [← E_const n (f (sortMass M))]
  refine E_close fun U hu => (hf.lip _ _).trans ?_
  rw [(hm.add (valid_lengths ha U)).dist_of_le (Multiset.le_add_right _ _),
    Multiset.sum_add,sum_lengths,(mem_classes.mp hu).2]
  exact le_of_eq (by ring)

omit hf in
theorem sticks_empty (hm : Valid M) (k : ℕ) :
    stickMean f M k 0 = f (sortMass M) := by
  have h : trial f M k 0 = fun _ => f (sortMass M) := by
    funext u
    unfold trial
    apply congrArg f
    apply dist_le_zero.mp
    rw [(hm.add (valid_sticks k le_rfl u)).dist_of_le (Multiset.le_add_right _ _),
      Multiset.sum_add,add_sub_cancel_left]
    exact sticks_amount k le_rfl u
  simp [stickMean,h]

theorem stick_error (hm : Valid M) (ha : 0 ≤ a) (k n : ℕ) :
    |cycleMean f M n a - stickMean f M k (n*a)| ≤ cutError C a k n := by
  induction k generalizing M n with
  | zero => simpa [cutError,stickMean,trial,sticks_zero] using skipped hf hm ha n
  | succ k ih =>
    rcases eq_zero_or_pos n with rfl|hn
    · rw [Nat.cast_zero,zero_mul,sticks_empty (f := f) hm]
      refine (skipped hf hm ha 0).trans ?_
      have := hf.nn
      simp only [Nat.cast_zero,mul_zero];unfold cutError;positivity
    let g (j : ℕ) := cycleMean f (j*a ::ₘ M) (n-j) a
    let B (j : ℕ) := cutError C a k (n-j) + C*(2*a)
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have ht := trial_cont hf hm (k+1) (mul_nonneg hpos.le ha)
    have h : ∑ j ∈ Icc 1 n, g j = n * cycleMean f M n a := by
      rw [cycleMean,← first_length]
      simp only [g,cycleMean,lengths,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,mul_sub,← h,stickMean,head_integral ht]
    refine (bin_compare hn g B (cond_cont ht) ?_).trans (cutError_step hf.nn ha _ _)
    intro j hj t ht'
    exact (abs_sub_le _ _ _).trans (add_le_add
      (ih (hm.cons (mul_nonneg (Nat.cast_nonneg j) ha)) (n-j))
      (first_stick hf hm ha k (mem_Icc.mp hj).2 t ht'))

end Dilute
