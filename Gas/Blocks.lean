module

public import Gas.SwingMat

/-!
# Iteration of the relative contraction with additive trace errors
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {A B D : Raw L N} {q : ℝ} (s : Switch N)

theorem circle_mono {A B : Raw L N} (h : ∀ X Y, A X Y ≤ B X Y) : circle A ≤ circle B :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _

theorem circle_mono_mul (d : Tail D) (h : ∀ X Y, A X Y ≤ B X Y) :
    circle (A*D) ≤ circle (B*D) := by
  apply circle_mono
  intro X Y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_le_sum fun Z _ => mul_le_mul_of_nonneg_right (h X Z) (d.nn _ _)

theorem circle_add (A B : Raw L N) : circle (A+B) = circle A + circle B := by
  simp only [circle,twisted,Matrix.add_apply,sum_add_distrib]

theorem Tail.pow (h : Tail A) (m : ℕ) : Tail (A^m) := by
  refine ⟨h.relabel.iterate m,?_⟩
  induction m with
  | zero => intro X Y;rw [pow_zero,Matrix.one_apply];split <;> norm_num
  | succ m ih =>
    intro X Y
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (ih _ _) (h.nn _ _)

theorem swing_blocks (h : Tail A) (hq : 0 ≤ q) (hq' : q ≤ 1) (m j b r : ℕ) :
    circle (swingMat s (q^m) (A^(m*j+b)) * A^r) ≤
      m * circle (swingMat s q (A^j) * A^(m*j+b+r-j)) := by
  induction m generalizing r with
  | zero =>
    have hz : swingMat s (q^0) (A^(0*j+b)) = 0 := by
      ext X Y
      rw [swingMat,of_apply,pow_zero,Matrix.zero_apply]
      exact swing.one ((h.pow _).nn _ _) ((h.pow _).nn _ _)
    rw [hz,Matrix.zero_mul,Nat.cast_zero,zero_mul]
    simp [circle,twisted]
  | succ m ih =>
    rw [pow_succ',Nat.succ_mul,show m*j+j+b=j+(m*j+b) by omega,pow_add A j]
    refine (circle_mono_mul (h.pow r)
      (swingMat_mul s (h.pow j) (h.pow (m*j+b)) hq hq' (q^m))).trans ?_
    rw [Matrix.add_mul,circle_add,Matrix.mul_assoc,← pow_add,
      Matrix.mul_assoc (A^j), (h.pow j).relabel.rotate,Matrix.mul_assoc,← pow_add]
    have hi := ih (r+j)
    rw [show m*j+b+(r+j)-j = m*j+b+r by omega] at hi
    rw [show j+(m*j+b)+r-j = m*j+b+r by omega,Nat.cast_succ,add_mul,one_mul ]
    linarith only [hi]

def violation (s : Switch N) (q : ℝ) (p : Perm N → ℝ) :=
  ∑ π, swing q (p π) (p (π*s.flip))

theorem violation_le (q : ℝ) (A : Raw L N) :
    violation s q (twisted A) ≤ circle (swingMat s q A) := by
  apply sum_le_sum
  intro π _
  exact swing.sum q (fun X => A X (X ∘ π)) (fun X => A X ((X ∘ π) ∘ s.flip))

theorem violation_blocks (h : Tail A) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {m j b : ℕ} (hw : m*j ≤ b) :
    violation s (q^m) (twisted (A^b)) ≤ m * circle (swingMat s q (A^j) * A^(b-j)) := by
  have hi := swing_blocks s h hq hq' m j (b-m*j) 0
  rw [Nat.add_sub_of_le hw,pow_zero,Matrix.mul_one] at hi
  exact (violation_le s _ _).trans hi

end Dilute
