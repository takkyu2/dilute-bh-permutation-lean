module

public import Gas.Meter

/-!
# Uniform spatial excess with an arbitrarily high inverse power
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D C g t β : ℝ} {m : ℕ}

def threshold (L : ℕ) (t D C : ℝ) (m : ℕ) :=
  C*D*peak L t / side L^2 + (4*(m+5) : ℝ) * depth L t D

def spill (D C g t : ℝ) (m : ℕ) (X : Config L N) :=
  ∑ x, max 0 (cloud g t x X - threshold L t D C m)

theorem spill_nn (D C g t : ℝ) (m : ℕ) (X : Config L N) : 0 ≤ spill D C g t m X :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem cloud_cap (D C g t : ℝ) (m : ℕ) (x : Site L) (X : Config L N) :
    cloud g t x X ≤ threshold L t D C m + spill D C g t m X := by
  rw [add_comm,← sub_le_iff_le_add]
  exact (le_max_right _ _).trans (single_le_sum (s := univ)
    (f := fun y => max 0 (cloud g t y X - threshold L t D C m))
      (fun _ _ => le_max_left _ _) (mem_univ x))

theorem spill_scalar (hl : 100 ≤ side L) (hd : 0 < D) (ht : 0 ≤ t) (m : ℕ) (z b : ℝ) :
    max 0 (z - (b + 4*(m+5)*depth L t D)) ≤
      (2*D/side L^(m+5)) * Real.exp (meter L t D * (z-b)) := by
  have hs := side_pos L
  have hu := meter_pos hl ht hd
  have he : meter L t D * (4*(m+5)*depth L t D) =
      ((4*(m+5):ℕ):ℝ)*Real.log (rootBox L) := by
    push_cast
    rw [mul_left_comm,show meter L t D * depth L t D = Real.log (rootBox L)
      from div_mul_cancel₀ _ (depth_pos L ht hd).ne']
  have hc : 1 ≤ 2*D*meter L t D := by
    have h := mul_le_mul_of_nonneg_right (depth_le L ht hd) hu.le
    have hf : depth L t D * meter L t D = Real.log (rootBox L) :=
      mul_div_cancel₀ _ (depth_pos L ht hd).ne'
    rw [hf] at h
    exact (root_log hl).trans h
  rw [max_le_iff]
  refine ⟨by positivity,?_⟩
  let x := z - (b + 4*(m+5)*depth L t D)
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hu' : x ≤ (2*D) * Real.exp (meter L t D * x) := by
    have h := Real.add_one_le_exp (meter L t D*x)
    linarith only [mul_le_mul_of_nonneg_right hc (le_of_not_ge hx),mul_le_mul_of_nonneg_left h
      (mul_nonneg zero_le_two hd.le),hd]
  refine hu'.trans_eq ?_
  rw [show meter L t D*x = meter L t D*(z-b) - meter L t D * (4*(m+5)*depth L t D)
    by unfold x;ring,he,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (root_pos L),pow_mul,root_four]
  ring

theorem Local.spill_bound {p : Law (Config L N)} (a : Local p C)
    (hl : 100 ≤ side L) (hd : 0 < D) (hg : 0 ≤ g) (hu : g ≤ D)
    (ha : g*N ≤ D*side L) (ht : 0 ≤ t) (m : ℕ) :
    p.avg (spill D C g t m) ≤ 4*D/side L^(m+2) := by
  let u := meter L t D
  let b := C*D*peak L t/side L^2
  have hs := side_pos L
  have h (x : Site L) : (p.avg fun X => max 0 (cloud g t x X - threshold L t D C m)) ≤
      (2*D/side L^(m+5))*2 := by
    refine (p.mono fun X => spill_scalar hl hd ht m (cloud g t x X) b).trans ?_
    simp only [Law.smul,mul_sub,Real.exp_sub,div_eq_mul_inv,Law.mul]
    have hw := a.cloud_mgf x ht hg (meter_pos hl ht hd).le (meter_peak hl ht hd hu x) ha
    change (2*D*(side L^(m+5))⁻¹) * (_ * (Real.exp (u*b))⁻¹) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact hw
  unfold spill
  rw [Law.sum]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show (Fintype.card (Site L):ℝ) = volume L from rfl,
    vol,pow_add,pow_add]
  field_simp
  ring

end Dilute
