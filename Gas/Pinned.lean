module

public import Gas.Stable
public import Gas.Overlap

/-!
# Positive linear functionals at a prescribed permutation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ} {D : Raw L N}

structure Tail (D : Raw L N) : Prop where
  relabel : uniformLabels D
  nn : ∀ X Y, 0 ≤ D X Y

def pinned (S : Segment L Ω) (D : Raw L N) (π : Perm N) (f : Family Ω N → ℝ) :=
  twisted (S.measure N f * D) π

namespace pinned

variable (S : Segment L Ω) (D : Raw L N) (π : Perm N)

theorem add (f h : Family Ω N → ℝ) :
    pinned S D π (fun w => f w + h w) = pinned S D π f + pinned S D π h := by
  change twisted (S.measure N (f+h) * D) π = _
  simp only [pinned,map_add,Matrix.add_mul,twisted,Matrix.add_apply,sum_add_distrib]

theorem sub (f h : Family Ω N → ℝ) :
    pinned S D π (fun w => f w - h w) = pinned S D π f - pinned S D π h := by
  change twisted (S.measure N (f-h) * D) π = _
  simp only [pinned,map_sub,Matrix.sub_mul,twisted,Matrix.sub_apply,sum_sub_distrib]

theorem scale (c : ℝ) (f : Family Ω N → ℝ) :
    pinned S D π (fun w => c * f w) = c * pinned S D π f := by
  change twisted (S.measure N (c • f) * D) π = _
  simp only [pinned,map_smul,smul_mul_assoc,twisted,Matrix.smul_apply,smul_eq_mul,← mul_sum]

theorem sum {ι : Type} (I : Finset ι) (f : ι → Family Ω N → ℝ) :
    pinned S D π (fun w => ∑ i ∈ I, f i w) = ∑ i ∈ I, pinned S D π (f i) := by
  have h : (fun w => ∑ i ∈ I, f i w) = ∑ i ∈ I, f i := by ext; simp
  rw [h,pinned,map_sum,Finset.sum_mul]
  simp only [pinned,twisted,Matrix.sum_apply]
  exact sum_comm

theorem one : pinned S D π (fun _ => 1) = twisted (S.matrix N * D) π := by
  rw [pinned,Segment.measure_base]

theorem total (f : Family Ω N → ℝ) : ∑ σ, pinned S D σ f = cut S D f := rfl

end pinned

namespace Tail

variable (d : Tail D) (π : Perm N)
include d

theorem mono {f h : Family Ω N → ℝ} (he : ∀ w, f w ≤ h w) :
    pinned S D π f ≤ pinned S D π h := by
  refine sum_le_sum fun X _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (d.nn _ _)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (he w) (S.fixed_nn _ _ _)

theorem nonneg {f : Family Ω N → ℝ} (he : ∀ w, 0 ≤ f w) : 0 ≤ pinned S D π f := by
  refine sum_nonneg fun X _ => ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun Y _ => mul_nonneg (sum_nonneg fun w _ =>
    mul_nonneg (he w) (S.fixed_nn _ _ _)) (d.nn _ _)

theorem mass_nn (S : Segment L Ω) : 0 ≤ twisted (S.matrix N * D) π :=
  (pinned.one S D π) ▸ d.nonneg (S := S) π (f := fun _ => 1) (fun _ => zero_le_one)

end Tail

namespace Control
variable (a : Control S N H) (d : Tail D) (π : Perm N) (s : Switch N)

include d

theorem transfer (f : Family Ω N → ℝ) (hf : s.external f) :
    pinned S D π (fun w => a.ratio s univ w * f w) =
      pinned S D (π*s.flip) (fun w => a.accept s w * f w) := by
  unfold pinned
  rw [← move_tip _ d.relabel]
  exact sum_congr rfl fun X _ => by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun Y _ => congrArg (· * _) (a.move s X Y f hf)

theorem transfer_one :
    pinned S D π (a.ratio s univ) = pinned S D (π*s.flip) (a.accept s) := by
  simpa only [mul_one] using a.transfer d π s (fun _ => 1) (fun _ _ _ => rfl)

theorem score_low :
    twisted (S.matrix N * D) π - twisted (S.matrix N * D) (π*s.flip) ≤
      pinned S D π (a.score s univ) := by
  unfold score
  rw [pinned.sub,pinned.one,a.transfer_one d,← pinned.one S D (π*s.flip)]
  exact sub_le_sub_left (d.mono _ fun w => sub_nonneg.mp (a.reject s w).1) _

theorem score_high :
    pinned S D π (a.score s univ) ≤ twisted (S.matrix N * D) π -
      twisted (S.matrix N * D) (π*s.flip) + pinned S D (π*s.flip) a.excess := by
  have h := d.mono (S := S) (π*s.flip) (f := fun w => 1-a.accept s w) (h := a.excess)
    (fun w => (a.reject s w).2)
  rw [pinned.sub,pinned.one] at h
  unfold score
  rw [pinned.sub,pinned.one,a.transfer_one d]
  linarith only [h]

end Control

end Dilute
