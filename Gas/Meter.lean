module

public import Gas.Moment

/-!
# Time dependent tilt for a uniform bound over all test positions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def rootBox (L : ℕ) := Real.sqrt (Real.sqrt (side L))

theorem root_pos (L : ℕ) : 0 < rootBox L := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (side_pos L))

theorem root_four (L : ℕ) : rootBox L^4 = side L := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,rootBox,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (side_pos L).le]

theorem root_log (hl : 100 ≤ side L) : 1 ≤ Real.log (rootBox L) := by
  have hr : 3 ≤ rootBox L := by
    by_contra! h
    have he := pow_lt_pow_left₀ h (root_pos L).le (by norm_num : (4:ℕ) ≠ 0)
    rw [root_four] at he
    linarith
  exact (Real.le_log_iff_exp_le (root_pos L)).mpr (by linarith [Real.exp_one_lt_d9])

theorem root_one (L : ℕ) : 1 ≤ rootBox L := by
  by_contra! h
  have he := pow_lt_pow_left₀ h (root_pos L).le (by norm_num : (4:ℕ) ≠ 0)
  rw [root_four,one_pow] at he
  unfold side at he
  linarith [Nat.cast_nonneg (α := ℝ) L]

variable {t D g : ℝ}

theorem walk_away (ht : rootBox L^6 < t) (x : Site L) :
    walk L t x x * side L^2 * rootBox L ≤ 64 := by
  have hp := root_pos L
  have h1 := root_one L
  have h0 : 0 < t := lt_trans (by positivity) ht
  have ha : rootBox L^3 ≤ Real.sqrt (1+t) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul,show 3*2=(6:ℕ) by decide]
    linarith only [ht]
  have hb : rootBox L^3 ≤ side L := by
    conv_rhs => rw [← root_four]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hc : 2 / Real.sqrt (1+t) + 2 / side L ≤ 4/rootBox L^3 := by
    refine (add_le_add (div_le_div_of_nonneg_left zero_le_two (by positivity) ha)
      (div_le_div_of_nonneg_left zero_le_two (by positivity) hb)).trans_eq ?_
    ring
  have hs := side_pos L
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((diag_wise h0 x x).trans
    (pow_le_pow_left₀ (by positivity) hc 3)) (sq_nonneg _)) hp.le).trans_eq ?_
  rw [← root_four]
  field_simp
  ring

def depth (L : ℕ) (t D : ℝ) := D * (walk L t 0 0 + 1/side L^2)
def meter (L : ℕ) (t D : ℝ) := Real.log (rootBox L) / depth L t D
def peak (L : ℕ) (t : ℝ) := Real.exp 64 + if t ≤ rootBox L^6 then rootBox L else 0

theorem peak_nn (L : ℕ) (t : ℝ) : 0 ≤ peak L t := by
  have := root_pos L
  unfold peak
  split <;> positivity

theorem depth_pos (L : ℕ) (ht : 0 ≤ t) (hd : 0 < D) : 0 < depth L t D := by
  have := side_pos L
  exact mul_pos hd (add_pos_of_nonneg_of_pos (walk_nonneg ht _ _) (by positivity))

theorem depth_le (L : ℕ) (ht : 0 ≤ t) (hd : 0 < D) : depth L t D ≤ 2*D := by
  have he : walk L t 0 0 ≤ 1 := (single_le_sum (s := univ) (f := walk L t 0)
    (fun _ _ => walk_nonneg ht _ _) (mem_univ 0)).trans_eq (walk_row t _)
  have hs : 1 ≤ side L := by unfold side;linarith [Nat.cast_nonneg (α := ℝ) L]
  have hh : 1/side L^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [depth,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) hd.le

theorem meter_pos (hl : 100 ≤ side L) (ht : 0 ≤ t) (hd : 0 < D) :
    0 < meter L t D := div_pos (zero_lt_one.trans_le (root_log hl)) (depth_pos L ht hd)

theorem meter_peak (hl : 100 ≤ side L) (ht : 0 ≤ t) (hd : 0 < D) (hg : g ≤ D) (x : Site L) :
    Real.exp (meter L t D*g*walk L t x x) ≤ peak L t := by
  have hr := root_pos L
  have hu := meter_pos hl ht hd
  have hx : walk L t x x = walk L t 0 0 := by simpa using walk_shift t (0 : Site L) 0 x
  rw [hx]
  let b := walk L t 0 0
  have hb : 0 ≤ b := walk_nonneg ht _ _
  have he : meter L t D * D * (b + 1/side L^2) = Real.log (rootBox L) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (depth_pos L ht hd).ne'
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hu.le) hb
  unfold peak
  split_ifs with hs
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [← Real.le_log_iff_exp_le hr]
    change meter L t D * g * b ≤ _
    linarith only [he,hm,mul_nonneg (mul_nonneg hu.le hd.le)
      (show 0 ≤ 1/side L^2 by positivity)]
  rw [add_zero,Real.exp_le_exp]
  have hw := walk_away (lt_of_not_ge hs) (0 : Site L)
  have hlog := Real.log_le_sub_one_of_pos hr
  have h1 : meter L t D * D / side L^2 ≤ rootBox L := by
    rw [div_eq_mul_one_div]
    linarith only [he,hlog,mul_nonneg (mul_nonneg hu.le hd.le) hb]
  have h2 := (div_le_iff₀ (by have := side_pos L;positivity)).mp h1
  exact hm.trans ((mul_le_mul_of_nonneg_right h2 hb).trans (by
    unfold b;linarith only [hw]))

end Dilute
