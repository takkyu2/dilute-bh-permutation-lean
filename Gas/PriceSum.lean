module

public import Gas.ScreenPrice
public import Gas.Spacing

/-!
# Uniform row bounds for all possible selections and matchings
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A J K H Q : ℝ}

theorem spacing_le (hk : 2 ≤ K) (hq : K ≤ Q) : z.spacing K ≤ z.spacing Q := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (zero_le_one.trans (z.spacing_min (hk.trans hq)))
  rw [z.spacing_cubed (by linarith),z.spacing_cubed (by linarith)]
  exact div_le_div_of_nonneg_right hq z.a.ρ.le

theorem spacing_change (hk : 2 ≤ K) (hq : K ≤ Q) :
    (z.spacing Q / z.spacing K)^3 = Q/K := by
  have hh : 0 < K := by linarith
  have hr := z.a.ρ
  rw [div_pow,z.spacing_cubed (hh.le.trans hq),z.spacing_cubed hh.le]
  field_simp

theorem crowd_degree {I : Finset (Fin z.N)} {X : z.X} (hk : 2 ≤ K)
    (hq : K ≤ Q) (hl : z.spacing K ≤ z.h) (hj : 0 ≤ J)
    (hs : Sparse I X (z.spacing K) J) (c : z.Point) :
    ((nearby I X c (z.spacing Q)).card:ℝ) ≤ 2000*J*(Q/K) := by
  rw [← z.spacing_change hk hq]
  exact hs.count hj (z.spacing_min hk) (hl.trans z.a.fits) _ (z.spacing_le hk hq)

def rowBill (H : ℝ) (X Y : z.X) (i j : Fin z.N) :=
  wingPeak D * (z.spreadPrice H (X i) (X j) + z.spreadPrice H (Y i) (Y j))

theorem rowBill_symm (H : ℝ) (X Y : z.X) (i j) :
    z.rowBill H X Y i j = z.rowBill H X Y j i := by
  rw [rowBill,rowBill,z.spreadPrice_symm H _ (X j),z.spreadPrice_symm H _ (Y j)]

theorem wingPeak_pos (hd : 0 < D) : 0 < wingPeak D := by unfold wingPeak;positivity

theorem rowBill_nn (hH : 0 ≤ H) (X Y : z.X) (i j) : 0 ≤ z.rowBill H X Y i j :=
  mul_nonneg (wingPeak_pos z.a.d0).le (add_nonneg (z.spreadPrice_nn hH _ _) (z.spreadPrice_nn hH _ _))

theorem end_total {I : Finset (Fin z.N)} {X : z.X} (hH : 0 ≤ H)
    (hq : 2 ≤ Q) (hl : z.spacing Q ≤ z.h) (hs : Spaced I X (z.spacing Q))
    {i} (hi : i ∈ I) :
    (∑ j ∈ I.erase i, z.spreadPrice H (X i) (X j)) ≤ 51200000000*H/Q := by
  have h1 : Spaced (I.erase i) X (z.spacing Q) :=
    fun _ hj _ hk => hs _ (mem_erase.mp hj).2 _ (mem_erase.mp hk).2
  have he := screen_sum (z.a.d1.trans z.a.h1) (z.spacing_min hq)
    (hl.trans z.a.fits) h1 (X i) (fun j hj =>
      (hs _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm).le)
  have hq' : 0 < Q := by linarith
  rw [z.spacing_cubed hq'.le] at he
  have hg := z.a.coupling
  have hh := z.a.hp
  have hr := z.a.ρ
  unfold spreadPrice
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  calc
    _ = (51200000000*H/Q)*(z.h^2*(z.g*rho z.L z.N)) := by field_simp;ring
    _ = _ := by rw [z.a.identity,mul_one]

theorem row_total {I : Finset (Fin z.N)} {X Y : z.X} (hH : 0 ≤ H)
    (hq : 2 ≤ Q) (hl : z.spacing Q ≤ z.h) (hs : Spaced I X (z.spacing Q))
    (ht : Spaced I Y (z.spacing Q)) {i} (hi : i ∈ I) :
    (∑ j ∈ I.erase i, z.rowBill H X Y i j) ≤ (wingPeak D*102400000000*H)/Q := by
  simp only [rowBill,← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (z.end_total hH hq hl hs hi)
    (z.end_total hH hq hl ht hi)) (wingPeak_pos z.a.d0).le).trans_eq (by ring)

end Trial

end Dilute
