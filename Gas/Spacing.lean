module

public import Gas.BallNet

/-!
# A scale containing a chosen mean number of particles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

def spacing (K : ℝ) := (K/rho z.L z.N)^((3:ℝ)⁻¹)

variable {K A : ℝ}

theorem spacing_cubed (hk : 0 ≤ K) :
    z.spacing K ^ 3 = K/rho z.L z.N := by
  have h := Real.rpow_inv_natCast_pow (div_nonneg hk z.a.ρ.le) (by decide : 3 ≠ 0)
  push_cast at h
  exact h

theorem spacing_min (hk : 2 ≤ K) : 1 ≤ z.spacing K :=
  Real.one_le_rpow ((le_div_iff₀ z.a.ρ).mpr (by rw [one_mul];exact z.density.trans hk))
    (by positivity)

theorem spacing_ratio (hk : 2 ≤ K) :
    (A*z.h/z.spacing K)^3 = A^3*z.loadB/K := by
  have hp : 0 < K := by linarith
  have hr := z.a.ρ
  rw [div_pow,z.spacing_cubed hp.le,Seed.loadB,cellMass]
  field_simp

theorem spacing_wide (hd : 2 ≤ K) (_hA : 0 < A) :
    ∀ᶠ z in experiments D, A*z.spacing K ≤ z.h := by
  filter_upwards [(load_grows D).eventually (eventually_ge_atTop (A^3*K))] with z hz
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) z.a.hp.le
  rw [mul_pow,z.spacing_cubed (by linarith),← mul_div_assoc,div_le_iff₀ z.a.ρ]
  exact hz.trans_eq (mul_comm _ _)

theorem spacing_cap (hk : 2 ≤ K) :
    ∀ᶠ z in experiments D, z.spacing K ≤ z.h := by
  simpa only [one_mul] using spacing_wide (D:=D) hk zero_lt_one

theorem good.powerset {z : Trial D} {b : ℝ} (Q : Finset z.Point)
    {P : Finset z.Point → z.Paths → Prop} (h : ∀ I ⊆ Q, z.good b (P I))
    (hq : (Q.card:ℝ) ≤ b/2*z.loadB) :
    z.good (b/2) (fun w => ∀ I ⊆ Q, P I w) := by
  have he := Stat.event_cover _ z.positive Q.powerset (fun I w => ¬P I w)
    (fun w => ¬∀ I ⊆ Q, P I w) (by
      intro w hw
      push Not at hw
      obtain ⟨I,hi,hp⟩ := hw
      exact ⟨I,mem_powerset.mpr hi,hp⟩)
  apply (he.trans (sum_le_sum (g:=fun _ => z.Z * Real.exp (-(b*z.loadB)))
    fun I hi => h I (mem_powerset.mp hi))).trans
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hu : (2:ℝ)^Q.card ≤ Real.exp (b/2*z.loadB) := by
    apply le_trans _ (Real.exp_le_exp.mpr hq)
    simpa only [mul_one,← Real.exp_nat_mul] using pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) Q.card
  apply (mul_le_mul_of_nonneg_right hu (mul_nonneg z.Zpos.le (Real.exp_pos _).le)).trans_eq
  rw [mul_left_comm,← Real.exp_add]; congr 2;ring

end Trial

end Dilute
