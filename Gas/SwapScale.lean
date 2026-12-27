module

public import Gas.CapPowers

/-!
# Choice of the cutoff for the growing diffusion window
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D T A δ n : ℝ}

theorem scale_ceil (ht : 4 ≤ T) (hn : T^5 ≤ (N:ℝ)) :
    0 < ⌈T^2⌉₊ ∧ (⌈T^2⌉₊:ℝ) ≤ 2*T^2 ∧ ⌈T^2⌉₊+⌈T^2⌉₊ ≤ N := by
  have h0 : 0 < T := by linarith
  have hm : (⌈T^2⌉₊:ℝ) ≤ 2*T^2 := by
    have h2 : 1 ≤ T^2 := by nlinarith
    linarith [Nat.ceil_lt_add_one (sq_nonneg T)]
  refine ⟨Nat.ceil_pos.mpr (by positivity),hm,?_⟩
  have h3 : 4 ≤ T^3 := ht.trans (le_self_pow₀ (by linarith) (by decide))
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg T)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  linarith only [h4,hn,hm]

theorem cap_swap (ht : 4 ≤ T) (hn : T^5 ≤ (N:ℝ)) (ha : 1 ≤ A) (hu : A ≤ T)
    (hd : 0 ≤ δ) (he : (N:ℝ)*δ ≤ 2*T) : swapError A δ ⌈T^2⌉₊ N ≤ 70/T := by
  obtain ⟨hm,hm',_⟩ := scale_ceil ht hn
  have hp : 0 < T := by linarith
  have hn' : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hA : 0 < A := by linarith
  have h1 : A / (⌈T^2⌉₊:ℝ) ≤ 1/T := by
    rw [div_le_div_iff₀ (by positivity) hp,one_mul]
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans
      ((sq T).symm.le.trans (Nat.le_ceil _))
  have h2 : A*δ ≤ 2/T := by
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hn'
    have h3 : T^3 ≤ T^5 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg T),hn,h3,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ (N:ℝ)*δ*T by positivity)]
  have h3 : (A+1)*(2*((⌈T^2⌉₊:ℝ)*(2*A+N*δ)/N)) ≤ 32/T := by
    refine le_trans (b := (2*T)*(2*(2*T^2*(4*T)/N))) ?_ ?_
    · have hx : A+1 ≤ 2*T := by linarith
      have hy : 2*A+N*δ ≤ 4*T := by linarith
      gcongr
    rw [le_div_iff₀ hp]
    field_simp
    linarith only [hn]
  unfold swapError
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem scale_large (hd : 4096 ≤ D) (hN : Real.exp (Real.exp (D^38)) ≤ N)
    (hr : rho L N ≤ 2) : 2*D^4 ≤ side L := by
  have hp : 0 < D := by linarith
  have hp' := side_pos L
  rw [rho,div_le_iff₀ (volume_pos _),vol] at hr
  have ht : 16*D^12 ≤ D^38 :=
    Cap.mul (by linarith : 2 ≤ D) (Cap.base (by linarith : 16 ≤ D))
      (le_refl _) (by norm_num) (by decide)
  have hu : (2*D^4)^3 ≤ side L^3 := by
    linarith only [ht,hN,hr,Real.add_one_le_exp (D^38),Real.add_one_le_exp (Real.exp (D^38))]
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hp'.le hu

end Dilute
