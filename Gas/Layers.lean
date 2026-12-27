module

public import Gas.Spatial

/-!
# Exponential weights for finite clouds with cubic volume growth
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {R A : ℝ}

theorem cubic_exp (n : ℕ) : Real.exp (-8*n) * ((n:ℝ)+1)^3 ≤ (1/2:ℝ)^n := by
  have hn : (n:ℝ)+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Nat.cast_succ]; linarith only [ih,Nat.cast_nonneg (α:=ℝ) n]
  have he : Real.exp (-8) * (2:ℝ)^3 ≤ 1/2 := by
    have h : 2^8 ≤ Real.exp (8:ℝ) := by
      rw [show (8:ℝ) = 8*(1:ℝ) by norm_num,show (8:ℝ)=(8:ℕ) by norm_num,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 8
    rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 3)
    (Real.exp_pos _).le)
  rw [mul_comm (-8:ℝ),Real.exp_nat_mul,← pow_mul,mul_comm n 3,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

theorem cubic_layer {ι : Type} (I : Finset ι) (f d : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, 0 ≤ d i)
    (hR : 0 < R) (ha : 0 ≤ A)
    (hb : ∀ r, R ≤ r → (∑ i ∈ I with d i ≤ r, f i) ≤ A*(r/R)^3) :
    (∑ i ∈ I, f i * Real.exp (-(d i/R))) ≤ 1024*A := by
  let S := fun n : ℕ => I.filter (fun i => d i < 8*n*R)
  have step (n : ℕ) : (∑ i ∈ S n, f i * Real.exp (-(d i/R))) ≤
      1024*A*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero =>
      simp [S,not_lt.mpr (hd _)]
    | succ n ih =>
      let r := 8*((n:ℝ)+1)*R
      have hr : R ≤ r := by unfold r;linarith only [hR,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hR.le]
      have ht : S n ⊆ S (n+1) := fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1, by rw [Nat.cast_succ];linarith only [(mem_filter.mp hi).2,hR]⟩
      have hm : S (n+1) \ S n ⊆ I.filter (fun i => d i ≤ r) := by
        intro i hi
        have hv := mem_filter.mp (mem_sdiff.mp hi).1
        exact mem_filter.mpr ⟨hv.1,by simpa only [Nat.cast_succ,r] using hv.2.le⟩
      rw [← sum_sdiff ht]
      have h1 (i) (hi : i ∈ S (n+1) \ S n) :
          f i * Real.exp (-(d i/R)) ≤ f i * Real.exp (-8*n) := by
        have hx : 8*n*R ≤ d i := not_lt.mp fun h =>
          (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_filter.mp (hm hi)).1,h⟩)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by rw [neg_mul,neg_le_neg_iff]; exact (le_div_iff₀ hR).mpr hx)) (hf i)
      apply (add_le_add (sum_le_sum h1) ih).trans
      rw [← sum_mul,pow_succ]
      have hw := (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => hf _)).trans (hb r hr)
      rw [show r/R=8*((n:ℝ)+1) by unfold r; field_simp] at hw
      linarith only [mul_le_mul_of_nonneg_right hw (Real.exp_pos (-8*n)).le,
        mul_le_mul_of_nonneg_left (cubic_exp n) ha]
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ i ∈ I, d i)/(8*R))
  rw [div_lt_iff₀ (by positivity)] at hn
  have he : S n = I := filter_true_of_mem fun i hi =>
    (single_le_sum (f:=d) (fun _ _ => hd _) hi).trans_lt (by linarith only [hn])
  exact he ▸ (step n).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))

end Dilute
