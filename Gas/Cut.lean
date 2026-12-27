module

public import Gas.Loop
public import Gas.Pay

/-!
# The unnormalised path integral with a distinguished block
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω) (D : Raw L N)

def cut : (Family Ω N → ℝ) →ₗ[ℝ] ℝ where
  toFun F := circle (S.measure N F * D)
  map_add' F G := by
    simp only [map_add,Matrix.add_mul,circle,twisted,Matrix.add_apply,sum_add_distrib]
  map_smul' c F := by
    simp only [map_smul,smul_mul_assoc,circle,twisted,Matrix.smul_apply,smul_eq_mul,← mul_sum]
    rfl

theorem cut_def (F : Family Ω N → ℝ) :
    cut S D F = circle (S.measure N F * D) := rfl

theorem cut_mono (hd : ∀ X Y, 0 ≤ D X Y) {F G : Family Ω N → ℝ} (h : ∀ a, F a ≤ G a) :
    cut S D F ≤ cut S D G := by
  apply sum_le_sum
  intro π _
  apply sum_le_sum
  intro X _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (hd _ _)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (h w) (S.fixed_nn _ _ _)

theorem cut_sum {ι : Type} [Fintype ι] (f : ι → Family Ω N → ℝ) :
    cut S D (fun w => ∑ i, f i w) = ∑ i, cut S D (f i) := by
  rw [← map_sum]
  congr
  ext
  simp

theorem cut_add (f g : Family Ω N → ℝ) :
    cut S D (fun w => f w + g w) = cut S D f + cut S D g := map_add _ _ _

theorem cut_scale (r : ℝ) (f : Family Ω N → ℝ) :
    cut S D (fun w => r * f w) = r * cut S D f := map_smul (cut S D) r f

variable {g t : ℝ} {n : ℕ} (hg : 0 ≤ g) (ht : 0 ≤ t) (k : ℕ)

def station (L N : ℕ) (g t : ℝ) (n k : ℕ) (F : Config L N → ℝ) :=
  circle (diagonal F * micro L N g t ^ (n+n+k))

theorem cut_start (F : Config L N → ℝ) :
    cut (two L hg ht n) (micro L N g t ^ k)
      (fun w => F ((two L hg ht n).start w)) = station L N g t n k F := by
  rw [cut_def,Segment.measure_start,two_matrix,Matrix.mul_assoc, ← pow_add]
  rfl

theorem cut_finish (F : Config L N → ℝ) :
    cut (two L hg ht n) (micro L N g t ^ k)
      (fun w => F ((two L hg ht n).finish w)) = station L N g t n k F := by
  have ha : uniformLabels (micro L N g t) := micro_relabel g t
  rw [cut_def,Segment.measure_finish,two_matrix,Matrix.mul_assoc,(ha.iterate _).rotate,
    Matrix.mul_assoc,← pow_add, Nat.add_comm k]
  rfl

theorem cut_first (s : MomentPair n) (F : Config L N → ℝ) :
    cut (two L hg ht n) (micro L N g t ^ k)
      (fun w => F (seen L s (Prod.fst ∘ w))) = station L N g t n k F := by
  have ha : uniformLabels (micro L N g t) := micro_relabel g t
  rw [cut_def,two,Segment.measure_first _ _ (fun v => F (seen L s v)),
    read_test hg ht s F,slice_matrix,Matrix.mul_assoc _ (_ ^ _),← pow_add, ha.time,
    show instant s + (n-instant s) + (n+k) = n+n+k by have := instant_le s; omega]
  rfl

theorem cut_second (s : MomentPair n) (F : Config L N → ℝ) :
    cut (two L hg ht n) (micro L N g t ^ k)
      (fun w => F (seen L s (Prod.snd ∘ w))) = station L N g t n k F := by
  have ha : uniformLabels (micro L N g t) := micro_relabel g t
  rw [cut_def,two,Segment.measure_second _ _ (fun v => F (seen L s v)),
    read_test hg ht s F,slice_matrix,← Matrix.mul_assoc,← Matrix.mul_assoc _ (_ ^ _),← pow_add,
    ha.time,show n + instant s + (n-instant s) + k = n+n+k by have := instant_le s; omega]
  rfl

end Dilute
