module

public import Gas.Frequency

/-!
# Lattice one-particle heat trace in the continuum diffusion limit
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {c u : ℝ}

def gaussian (c : ℝ) (z : ℤ) := Real.exp (-c * (z:ℝ)^2)

def theta (u : ℝ) := ∑' z : ℤ × ℤ × ℤ,
  Real.exp (-4 * Real.pi^2 * u * ((z.1:ℝ)^2 + (z.2.1:ℝ)^2 + (z.2.2:ℝ)^2))

theorem gaussian_sum (hc : 0 < c) : Summable (gaussian c) := by
  have h : Summable fun n : ℕ => Real.exp (-c * (n:ℝ)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
      (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    intro n
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hl : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    linarith only [mul_le_mul_of_nonneg_left hl hc.le]
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [gaussian] using h,by simpa [gaussian] using h⟩

theorem theta_product (hu : 0 < u) :
    theta u = (∑' z, gaussian (4*Real.pi^2*u) z)^3 := by
  let c := 4*Real.pi^2*u
  have hp : 0 < c := by have := Real.pi_pos;unfold c;positivity
  have hs := gaussian_sum hp
  have hn : 0 ≤ gaussian c := fun _ => (Real.exp_pos _).le
  have hh := hs.mul_of_nonneg hs hn hn
  change _ = (∑' z, gaussian c z)^3
  rw [pow_succ',sq,tsum_mul_tsum_of_summable_norm hs.norm hs.norm,
    tsum_mul_tsum_of_summable_norm hs.norm hh.norm]
  exact tsum_congr fun z => by simp only [gaussian,← Real.exp_add,c];congr 1;ring

theorem theta_pos (hu : 0 < u) : 0 < theta u := by
  rw [theta_product hu]
  exact pow_pos (Summable.tsum_pos (gaussian_sum (by have := Real.pi_pos;positivity))
    (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)) _

def modeZ (L : ℕ) (u : ℝ) (z : ℤ) :=
  if (z : CircleIndex L).valMinAbs = z then
    Real.exp (-u * (side L^2 * oneE (L := L) z)) else 0

theorem traceZ (L : ℕ) (t : ℝ) :
    traceOne L t = (∑' z, modeZ L (t/side L^2) z)^3 := by
  rw [trace_product,tsum_eq_sum (s := univ.image (fun x : CircleIndex L => x.valMinAbs))]
  · rw [sum_image ZMod.injective_valMinAbs.injOn]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [modeZ,ZMod.coe_valMinAbs,ite_eq_left rfl,BH.weight]
    have := side_pos L
    congr 1
    field_simp
  intro z hz
  rw [modeZ,ite_eq_right (fun he => hz (mem_image.mpr ⟨_,mem_univ _,he⟩))]

theorem modeZ_bound (hc : 0 < c) (hu : c ≤ u) (L : ℕ) (z : ℤ) :
    ‖modeZ L u z‖ ≤ gaussian (16*c) z := by
  rw [modeZ,gaussian]
  split_ifs with hz
  · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    have ht := oneE_lower (z : CircleIndex L)
    have hs := side_pos L
    rw [div_le_iff₀ (by positivity),radius,hz] at ht
    have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by
      rcases z.natAbs_eq with h|h
      · conv_rhs => rw [h,Int.cast_natCast]
      conv_rhs => rw [h,Int.cast_neg,Int.cast_natCast,neg_sq]
    rw [he] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (hc.le.trans hu),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (z:ℝ))]
  rw [norm_zero];exact (Real.exp_pos _).le

end Dilute
