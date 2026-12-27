module

public import Gas.Packing

/-!
# An inverse-square potential with exponential decay on separated sets
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def inverseSphere (h r : ℝ) := 1/(1+r)^2 * Real.exp (-(r/(8*h)))

theorem inverseSphere_nn (h r : ℝ) : 0 ≤ inverseSphere h r :=
  mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le

theorem exp_grid {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∑ j ∈ range n, Real.exp (-(((j:ℝ)+1)/s))) ≤ s := by
  let f := fun i : ℕ => s * Real.exp (-((i:ℝ)/s))
  have h (j : ℕ) : Real.exp (-(((j:ℝ)+1)/s)) ≤ f j - f (j+1) := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/s))
      (Real.exp_pos (-(((j:ℝ)+1)/s))).le
    rw [← Real.exp_add,show (1:ℝ)/s + -(((j:ℝ)+1)/s) = -((j:ℝ)/s) by ring] at he
    unfold f
    rw [Nat.cast_succ]
    field_simp at he
    linarith only [he]
  apply (sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_range_sub']
  simp only [f,Nat.cast_zero,zero_div,neg_zero,Real.exp_zero,mul_one]
  exact sub_le_self _ (by positivity)

theorem inverse_total {h : ℝ} (hh : 1 ≤ h) (x : Site L) :
    (∑ y, inverseSphere h (separation x y)) ≤ 210*h := by
  have hp := zero_lt_one.trans_le hh
  let q (y : Site L) := inverseSphere h (shell y)
  let v (j : ℕ) := 1/((j:ℝ)+1)^2 * Real.exp (-(((j:ℝ)+1)/(8*h)))
  have hb := by_shell L q v (fun _ => by unfold v;positivity) (by
    intro j p he
    simp only [q,he,Nat.cast_succ,v,inverseSphere]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)) (Real.exp_pos _).le)
  have he (j : ℕ) : 26*((j:ℝ)+1)^2*v j =
      26*Real.exp (-(((j:ℝ)+1)/(8*h))) := by unfold v;field_simp
  have h0 : q 0 = 1 := by simp [q,inverseSphere,(shell_eq_zero (0:Site L)).mpr rfl]
  simp only [he,h0,← mul_sum] at hb
  have ht := exp_grid (show 0 < 8*h by positivity) ((L+3)/2)
  change (∑ y, q (x-y)) ≤ _
  rw [show (fun y => q (x-y)) = (fun y => q (Equiv.subLeft x y)) from rfl,
    Equiv.sum_comp]
  linarith only [hh,hb,ht]

def screen (h r : ℝ) := 1/r^2 * Real.exp (-(r/(4*h)))

theorem screen_nn (h r : ℝ) : 0 ≤ screen h r :=
  mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le

theorem screen_local {h d : ℝ} (hh : 0 < h) (hd : 1 ≤ d)
    {x y z : Site L} (hx : d ≤ separation x y) (hy : separation y z ≤ d/2) :
    screen h (separation x y) ≤ 9 * inverseSphere h (separation x z) := by
  have he : separation x z ≤ 2*separation x y := by
    linarith only [sep_triangle x y z,hx,hy,hd]
  have hp := sep_nn x z
  have hq := (zero_lt_one.trans_le hd).trans_le hx
  rw [screen,inverseSphere,← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ (show 0 ≤ 1 + separation x z by positivity)
      (show 1 + separation x z ≤ 3*separation x y by linarith) 2]
  field_simp;linarith

theorem screen_sum {ι : Type} {I : Finset ι} {X : ι → Site L} {d h : ℝ}
    (hh : 1 ≤ h) (hd : 1 ≤ d) (hl : d ≤ side L)
    (hs : Spaced I X d) (x : Site L) (he : ∀ i ∈ I, d ≤ separation x (X i)) :
    (∑ i ∈ I, screen h (separation x (X i))) ≤ 16000*h/d^3 := by
  have hp := zero_lt_one.trans_le hd
  let q := fun y => 9 * inverseSphere h (separation x y)
  have hn (y) : 0 ≤ q y := mul_nonneg (by norm_num) (inverseSphere_nn _ _)
  have hv (i) (hi : i ∈ I) :
      (d/2)^3 * screen h (separation x (X i)) ≤
        ∑ y, flag (separation y (X i) ≤ d/2) * q y := by
    have hq : (d/2)^3 ≤ ∑ y, flag (separation y (X i) ≤ d/2) := by
      rw [sum_flag]
      apply (region_lower (X i) (half_pos hp).le ((half_le_self hp.le).trans hl)).trans
      exact Nat.cast_le.mpr (card_le_card fun y hy => mem_filter.mpr
        ⟨mem_univ _, by rw [sep_symm]; exact mem_region.mp hy⟩)
    apply (mul_le_mul_of_nonneg_right hq (screen_nn _ _)).trans
    rw [sum_mul]
    apply sum_le_sum
    intro y _
    unfold flag
    split
    next h' =>
      rw [one_mul,one_mul]
      exact screen_local (zero_lt_one.trans_le hh) hd (he i hi) (by rw [sep_symm];exact h')
    simp
  have ht := sum_le_sum (s:=I) hv
  rw [← mul_sum,sum_comm] at ht
  simp only [← sum_mul,sum_flag] at ht
  have hu := ht.trans (sum_le_sum (s:=univ) fun y _ =>
    mul_le_of_le_one_left (hn y) (hs.sparse.ball zero_le_one y))
  unfold q at hu
  rw [← mul_sum] at hu
  rw [le_div_iff₀ (pow_pos hp _)]
  linarith only [hu,inverse_total hh x,hh]

end Dilute
