module

public import Gas.TwoHalves
public import Gas.Switch
public import Gas.Canonical

/-!
# A uniform heat kernel minorant on the small tori, from the microscopic interaction
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M n k : ℕ} {g β t G ε : ℝ}
namespace Winter

theorem contact_cap (X : Config L N) : pairs (pack X) ≤ (N:ℝ)^2 := by
  rw [← contact_eq,contact]
  have hh : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0:ℝ) else if X i = X j then 1 else 0) ≤
      ∑ _i : Fin N, ∑ _j : Fin N, (1:ℝ) := by
    refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
    split_ifs <;> norm_num
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,sq_nonneg (N:ℝ)]

theorem micro_min (hg : 0 ≤ g) (ht : 0 ≤ t) (X Y : Config L N) :
    Real.exp (-t * (g*N^2)) * micro L N 0 t X Y ≤ micro L N g t X Y := by
  simp only [micro,of_apply,weight,zero_mul,zero_div,mul_zero,Real.exp_zero,one_mul]
  apply mul_le_mul_of_nonneg_right _ (lift_walk_nonneg ht _ _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
  linarith only [mul_le_mul_of_nonneg_left (contact_cap X) hg,
    mul_le_mul_of_nonneg_left (contact_cap Y) hg]

theorem iter_min (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (X Y : Config L N) :
    Real.exp (-t * (g*N^2)) ^ n * (micro L N 0 t ^ n) X Y ≤ (micro L N g t ^ n) X Y := by
  induction n generalizing Y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n,pow_succ _ n,pow_succ _ n,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro Z _
    rw [mul_mul_mul_comm]
    exact mul_le_mul (ih Z) (micro_min hg ht _ _)
      (mul_nonneg (Real.exp_pos _).le ((micro_sub le_rfl ht).pos _ _))
      (((micro_sub hg ht).pow _).pos _ _)

theorem kernel_min (hg : 0 ≤ g) (ht : 0 < t) (X Y : Config L N) :
    Real.exp (-t * (g*N^2)) * liftAll N (walk L t) X Y ≤ paths L N g t X Y := by
  apply ge_of_tendsto (mesh_limit hg ht X Y)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := iter_min hg (show 0 ≤ t / n by positivity) n X Y
  rw [← Real.exp_nat_mul,show (n:ℝ) * (-(t/n) * (g*N^2)) = -t * (g*N^2) by
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']] at hh
  change _ * mesh L N 0 t n X Y ≤ mesh L N g t n X Y at hh
  rwa [mesh_zero _ _ _ hn] at hh

def tiny (M : ℕ) (G : ℝ) := Real.exp (256*(G*M^2)) * 8192^M

theorem tiny_ratio (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (hl : side L ≤ 16)
    (X Y Z : Config L N) :
    paths L N g (side L^2) X Y ≤ tiny M G * paths L N g (side L^2) X Z := by
  have hs := side_pos L
  have ht := pow_pos hs 2
  have hw (x y : Site L) : (1:ℝ)/8192 ≤ walk L (side L^2) x y := by
    apply le_of_mul_le_mul_left _ (volume_pos L)
    have hv : volume L ≤ 4096 := by
      rw [vol];exact (pow_le_pow_left₀ hs.le hl 3).trans (by norm_num)
    linarith only [hv,(mix_half (Half.full _) x y).1]
  have h0 : (1/(8192:ℝ))^M ≤ liftAll N (walk L (side L^2)) X Z := by
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8192) (by norm_num) hm).trans
    simpa only [liftAll,tens,of_apply,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=univ) (f:=fun _ : Fin N => (1:ℝ)/8192) (fun _ _ => by norm_num)
        (fun i _ => hw (X i) (Z i))
  have he : Real.exp (-(256*(G*M^2))) ≤ Real.exp (-(side L^2)*(g*N^2)) := by
    rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    refine mul_le_mul ((pow_le_pow_left₀ hs.le hl 2).trans (by norm_num)) ?_
      (by positivity) (by norm_num)
    exact mul_le_mul hG (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2)
      (by positivity) (hg.trans hG)
  have h := (mul_le_mul he h0 (by positivity) (Real.exp_pos _).le).trans (kernel_min hg ht X Z)
  have b := paths_sub (N:=N) (L:=L) hg ht.le
  apply le_trans ((single_le_sum (fun i _ => b.pos X i) (mem_univ Y)).trans (b.row X))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by unfold tiny;positivity))
  rw [tiny,Real.exp_neg,one_div,inv_pow,← mul_inv,mul_inv_cancel₀ (by positivity)]

end Winter

end Dilute
