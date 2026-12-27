module

public import Gas.Transport
public import Gas.Face

/-!
# A two-wing disintegration of every named permutation mass
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

abbrev U := outsideW z.S z.gap
abbrev P := z.S.matrix z.N
abbrev totalWing := z.toSeed.full z.n

theorem U_nn (Y Z : z.X) : 0 ≤ z.U Y Z :=
  raw_product_nn (raw_product_nn z.S.matrix_nn z.a.gap_nn) z.S.matrix_nn Y Z

theorem U_labels : uniformLabels z.U := ((matrix_relabel _).mul z.a.gap_labels).mul (matrix_relabel _)

theorem P_symm (X Y : z.X) : z.P X Y = z.P Y X :=
  congrArg (fun A : Raw z.L z.N => A Y X) (wing_symm _ _ _ _ _ _)

theorem U_symm (X Y : z.X) : z.U X Y = z.U Y X := by
  have he : z.Uᵀ = z.U := by
    unfold U outsideW S gap gapKernel
    rw [transpose_mul,transpose_mul,wing_symm,paths_symm,Matrix.mul_assoc]
  exact congrArg (fun A => A Y X) he

def thread (X : z.X) (w : z.Paths) := if X = z.S.start w then z.S.value w else 0
def sheet (X : z.X) (w v : z.Paths) (π : Perm z.N) :=
  z.thread X w * z.thread X v * z.U (z.S.finish v) (z.S.finish w ∘ π)

theorem thread_nn (X : z.X) (w) : 0 ≤ z.thread X w := by
  rw [thread];split;exact z.S.value_nn w
  exact le_rfl

theorem sheet_nn (X : z.X) (w v) (π) : 0 ≤ z.sheet X w v π :=
  mul_nonneg (mul_nonneg (z.thread_nn _ _) (z.thread_nn _ _)) (z.U_nn _ _)

theorem sheet_face {X : z.X} {w v π} (he : z.sheet X w v π ≠ 0) :
    X = z.S.start w ∧ X = z.S.start v := by
  unfold sheet thread at he
  split_ifs at he <;> simp_all

theorem sheet_flip (X : z.X) (w v) (π) : z.sheet X w v π = z.sheet X v w π⁻¹ := by
  rw [sheet,sheet,mul_comm (z.thread X w),z.U_symm,← z.U_labels π.symm]
  simp [Function.comp_def]

theorem thread_sum (X : z.X) (F : z.Paths → ℝ) (f : z.X → ℝ) :
    (∑ w, z.thread X w * F w * f (z.S.finish w)) =
      ∑ Y, z.S.measure z.N F X Y * f Y := by
  simp only [Segment.measure_apply,sum_mul]
  rw [sum_comm (s:=(univ : Finset z.X))]
  apply sum_congr rfl
  intro w _
  simp [Segment.fixed,thread,ite_and,mul_ite,mul_comm]

def stitch (A B : z.X → ℝ) (π : Perm z.N) :=
  ∑ Z, ∑ Y, A Y * B Z * z.U Z (Y ∘ π)

theorem sheet_stitch (X : z.X) (π : Perm z.N) (f g : z.Paths → ℝ) :
    (∑ w, ∑ v, z.sheet X w v π * f w * g v) =
      z.stitch (z.S.measure z.N f X) (z.S.measure z.N g X) π := by
  have he (w : z.Paths) :
      (∑ v, z.sheet X w v π * f w * g v) = ∑ Z, z.S.measure z.N g X Z *
        (z.thread X w * f w * z.U Z (z.S.finish w ∘ π)) := by
    rw [← z.thread_sum X g (fun Z => z.thread X w*f w*z.U Z (z.S.finish w ∘ π))]
    exact sum_congr rfl fun _ _ => by unfold sheet;ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro Z _
  rw [← mul_sum,z.thread_sum X f (fun Y => z.U Z (Y ∘ π)),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sheet_right (π : Perm z.N) (g : z.Paths → ℝ) :
    (∑ X, ∑ w, ∑ v, z.sheet X w v π * g v) = pinned z.S (z.U * z.P) π g := by
  apply sum_congr rfl
  intro X _
  have he := z.sheet_stitch X π (fun _ => 1) g
  simp only [mul_one,Segment.measure_base] at he
  rw [he,Matrix.mul_apply]
  apply sum_congr rfl
  intro Z _
  rw [Matrix.mul_apply,mul_sum]
  refine Fintype.sum_equiv (rename π) _ _ fun Y => ?_
  rw [rename_apply,z.P_symm (Y ∘ π)]
  unfold P
  rw [matrix_relabel z.S π]
  ring

theorem sheet_total (π : Perm z.N) :
    (∑ X, ∑ w, ∑ v, z.sheet X w v π) = twisted z.totalWing π := by
  simpa only [mul_one,pinned.one] using z.sheet_right π (fun _ => 1)

theorem sheet_B (g : z.Paths → ℝ) :
    (∑ π, ∑ X, ∑ w, ∑ v, z.sheet X w v π * g v) = z.expectation g := by
  simp_rw [z.sheet_right]
  rfl

theorem sheet_A (f : z.Paths → ℝ) :
    (∑ π, ∑ X, ∑ w, ∑ v, z.sheet X w v π * f w) = z.expectation f := by
  rw [← z.sheet_B]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (· * _) (z.sheet_flip _ _ _ _)

end Trial

end Dilute
