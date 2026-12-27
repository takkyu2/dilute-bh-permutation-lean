module

public import Gas.ProbeBall

/-!
# Simultaneous local lower bounds on the common face
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Trial
variable {D : ℝ}

theorem face_good {a : ℝ} (ha : 0 < a)
    (P : ∀ u : Seed D, Site u.L → Fock u.L u.N → Prop)
    (hp : ∀ u c, canonicalProb u.g u.β⁻¹ (fun m => ¬P u c m) ≤ Real.exp (-(a*u.loadB))) :
    Typical (fun z w => ∀ x, P z.toSeed x (pack (z.S.start w))) := by
  apply Typical.allSites (half_pos ha)
  filter_upwards [static_bound _ _ (fun u => Real.exp_pos (-(a*u.loadB))) hp,
    room (half_pos ha) 2 0 (D:=D)] with z hz hr
  intro x
  apply (hz x).trans
  rw [pow_zero,mul_one] at hr
  rw [mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ z.Zpos.le
  apply (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add];congr 1;ring

theorem abundant (hd : 0 < D) :
    Typical (D:=D) (fun z w => ∀ x, coreRate D * z.loadB ≤
      ((census (coreRadius D*z.h) x (z.S.start w)).card:ℝ)) := by
  have hn : 0 < 1/D^466 := by positivity
  have h1 := face_good hn (D:=D) (fun u c m =>
    (u.loadB/D^452)/2 < countW (probe u.h D c) m) (by
      intro u c
      simp only [not_lt,one_div,inv_mul_eq_div]
      exact u.a.probe_shortage c)
  have h2 := face_good hn (D:=D) (fun u c m =>
    countW (wideHalo u.h D c) m < D^205*u.loadB) (by
      intro u c
      simp only [not_lt,one_div,inv_mul_eq_div]
      exact u.a.wideHalo_tail c)
  exact (h1.and h2).mono fun z w ⟨h,g⟩ c => z.a.probe_count _ (h c) (g c)

end Trial

end Dilute
