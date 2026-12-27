module

public import Gas.Typical

/-!
# A static event at the common face of the two outward pieces
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Seed
variable (u : Seed D)

abbrev wingM (n : ℕ) := (wing u.L u.a.coupling.le u.h D n).matrix u.N
abbrev outer (n : ℕ) := outsideW (wing u.L u.a.coupling.le u.h D n)
  (gapKernel u.L u.N u.g u.β u.h D)
abbrev full (n : ℕ) := u.wingM n * (u.outer n * u.wingM n)

theorem full_limit : MatLimit u.full (paths u.L u.N u.g u.β) := by
  have h := u.a.wing_limit u.N
  have hf := MatLimit.const (gapKernel u.L u.N u.g u.β u.h D)
  convert h.mul (((h.mul hf).mul h).mul h) using 1
  · rfl
  rw [gapKernel,← paths_add,← paths_add,← paths_add,← paths_add];congr 1;ring

theorem face_limit (F : Fock u.L u.N → ℝ) :
    Tendsto (fun n => (Trial.mk u n).expectation
      (fun w => F (pack ((Trial.mk u n).S.start w)))) atTop
      (𝓝 (totalMass u.L u.N u.g u.β * testAvg (N:=u.N) u.g u.β 0 F)) := by
  let V := diagonal (fun X => F (pack X))
  have hm := circle_limit ((MatLimit.const V).mul u.full_limit)
  have h1 : circle (V*paths u.L u.N u.g u.β) =
      totalMass u.L u.N u.g u.β * testAvg u.g u.β 0 F := by
    rw [circle_eq,norm_eq,mul_assoc,sectorZ,testAvg_eq]
    exact congrArg _ (trace_halfCols (fun X => F (pack X)) _ _)
  rw [h1] at hm
  apply hm.congr
  intro n
  change circle (V * (u.wingM n * (u.outer n * u.wingM n))) =
    cut _ _ (fun w => (fun X => F (pack X)) ((Trial.mk u n).S.start w))
  rw [cut_def,Segment.measure_start _ (fun X => F (pack X)),Matrix.mul_assoc]

theorem face_probability (E : Fock u.L u.N → Prop) :
    Tendsto (fun n => (Trial.mk u n).weightOf
      (fun w => E (pack ((Trial.mk u n).S.start w)))) atTop
      (𝓝 (totalMass u.L u.N u.g u.β * canonicalProb u.g u.β⁻¹ E)) := by
  have h := u.face_limit (fun m => flag (E m))
  rw [testAvg_diag,ext_state _ _ _ u.a.warm] at h
  simp only [flag,mul_ite,mul_one,mul_zero] at h
  exact h

end Seed

namespace Trial

theorem static_bound (E : ∀ u : Seed D, Site u.L → Fock u.L u.N → Prop)
    (r : Seed D → ℝ) (hr : ∀ u, 0 < r u)
    (he : ∀ u c, canonicalProb u.g u.β⁻¹ (E u c) ≤ r u) :
    ∀ᶠ z in experiments D, ∀ c, z.weightOf (fun w => E z.toSeed c (pack (z.S.start w))) ≤
      2*z.Z*r z.toSeed := by
  apply fine
  intro u
  have hp := norm_pos u.L u.N u.g u.β
  change ∀ᶠ n in atTop, ∀ c : Site u.L, (Trial.mk u n).weightOf
    (fun w => E u c (pack ((Trial.mk u n).S.start w))) ≤ 2*totalMass u.L u.N u.g u.β*r u
  rw [Filter.eventually_all]
  intro c
  refine (u.face_probability (E u c)).eventually (eventually_le_nhds
    (show _ < 2*totalMass u.L u.N u.g u.β*r u from ?_))
  exact (mul_le_mul_of_nonneg_left (he u c) hp.le).trans_lt (by linarith only [mul_pos hp (hr u)])

end Trial

end Dilute
