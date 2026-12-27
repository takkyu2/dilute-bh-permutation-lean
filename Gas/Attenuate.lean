module

public import Gas.Blocks

/-!
# Attenuation per interval from two-path resampling
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ} {A D : Raw L N} (s : Switch N)

theorem measure_mono (S : Segment L Ω) {f h : Family Ω N → ℝ} (hf : ∀ w, f w ≤ h w)
    (X Y : Config L N) : S.measure N f X Y ≤ S.measure N h X Y :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hf w) (S.fixed_nn _ _ _)

theorem measure_nn (S : Segment L Ω) {f : Family Ω N → ℝ} (hf : ∀ w, 0 ≤ f w)
    (X Y : Config L N) : 0 ≤ S.measure N f X Y :=
  sum_nonneg fun w _ => mul_nonneg (hf w) (S.fixed_nn _ _ _)

namespace Control
variable (a : Control S N H)

theorem direct_step (X Y : Config L N) :
    S.matrix N X (Y ∘ s.flip) ≤ R H * S.matrix N X Y + S.measure N a.excess X (Y ∘ s.flip) := by
  have h1 := a.move s X Y (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h1
  have h2 := measure_mono S (f := fun w => 1-a.accept s w) (h := a.excess)
    (fun w => (a.reject s w).2) X (Y ∘ s.flip)
  change S.measure N ((fun _ => 1) - a.accept s) X (Y ∘ s.flip) ≤ _ at h2
  rw [map_sub,Matrix.sub_apply,Segment.measure_base,← h1] at h2
  have h3 := measure_mono S (f := a.ratio s univ) (h := R H • (fun _ => 1)) (fun w => by
    rw [Pi.smul_apply,smul_eq_mul,mul_one]; exact a.rat_bound _ _ _ _ _) X Y
  rw [map_smul,Segment.measure_base,Matrix.smul_apply,smul_eq_mul] at h3
  linarith only [h2,h3]

def rate (H : ℝ) := 1-(R H)⁻¹

theorem rate_range (h : 0 < H) : 0 ≤ rate H ∧ rate H < 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (R_one h)),sub_lt_self _ (inv_pos.mpr (rpos h))⟩

theorem direct_swing (X Y : Config L N) :
    swingMat s (rate H) (S.matrix N) X Y ≤
      S.measure N a.excess X Y + S.measure N a.excess X (Y ∘ s.flip) := by
  have h := a.direct_step s X (Y ∘ s.flip)
  rw [s.cancel] at h
  exact swing.clipped (R_one a.hp) (S.matrix_nn _ _) (S.matrix_nn _ _) (measure_nn S a.nn _ _)
    (measure_nn S a.nn _ _) h (a.direct_step s X Y)

theorem cut_swing (hd : Tail D) :
    circle (swingMat s (rate H) (S.matrix N) * D) ≤ 2 * cut S D a.excess := by
  let U := S.measure N a.excess
  let V : Raw L N := Matrix.of fun X Y => U X (Y ∘ s.flip)
  have he (π : Perm N) : twisted (V*D) π = twisted (U*D) (π*s.flip) := by
    rw [← move_tip U hd.relabel]
    simp only [twisted,V,Matrix.mul_apply,of_apply]
  refine (circle_mono_mul (A := swingMat s (rate H) (S.matrix N)) (B := U+V) hd
    (a.direct_swing s)).trans_eq ?_
  rw [Matrix.add_mul,circle_add,two_mul,cut_def]
  change _ + (∑ π, twisted (V*D) π) = _
  simp only [he]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.mulRight s.flip) (twisted (U*D)))

end Control

end Dilute
