module

public import Gas.Swing

/-!
# Pointwise contraction under concatenation of heat kernels
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {A B : Raw L N} {q r : ℝ} (s : Switch N)

def swingMat (q : ℝ) (A : Raw L N) : Raw L N :=
  Matrix.of fun X Y => swing q (A X Y) (A X (Y ∘ s.flip))

theorem swingMat_nn (q : ℝ) (A : Raw L N) (X Y : Config L N) : 0 ≤ swingMat s q A X Y :=
  swing.nn _ _ _

theorem Switch.cancel (Y : Config L N) : (Y ∘ s.flip) ∘ s.flip = Y := by
  funext i;simp

theorem Switch.balance (f : Config L N → ℝ) :
    (∑ Y, (f Y + f (Y ∘ s.flip))) = 2 * ∑ Y, f Y := by
  rw [sum_add_distrib,two_mul,(show (∑ Y, f (Y ∘ s.flip)) = ∑ Y, f Y from
    Equiv.sum_comp (rename s.flip) f)]

theorem uniformLabels.tip (ha : uniformLabels A) (X Y : Config L N) :
    A (X ∘ s.flip) Y = A X (Y ∘ s.flip) := by
  simpa only [s.cancel] using ha s.flip X (Y ∘ s.flip)

theorem paired_sum (hb : uniformLabels B) (A : Raw L N) (X Z : Config L N) :
    (∑ Y, (A X Y * B Y Z + A X (Y ∘ s.flip) * B Y (Z ∘ s.flip))) = 2*(A*B) X Z := by
  rw [Matrix.mul_apply,← s.balance (fun Y => A X Y * B Y Z)]
  exact sum_congr rfl fun Y _ => by simp only [hb.tip s]

theorem swingMat_mul (ha : Tail A) (hb : Tail B) (hq : 0 ≤ q) (hq' : q ≤ 1) (r : ℝ)
    (X Z : Config L N) :
    swingMat s (q*r) (A*B) X Z ≤ (swingMat s q A * B + A * swingMat s r B) X Z := by
  have he (Y : Config L N) : swingMat s q A X (Y ∘ s.flip) = swingMat s q A X Y := by
    simp only [swingMat,of_apply,s.cancel];rw [swing.symm]
  have hf (Y : Config L N) : swingMat s r B (Y ∘ s.flip) Z = swingMat s r B Y Z := by
    simp only [swingMat,of_apply,hb.relabel.tip s,s.cancel];rw [swing.symm]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 from zero_lt_two)
  rw [swingMat,of_apply,← swing.scale _ _ _ zero_le_two,← paired_sum s hb.relabel,
    ← paired_sum s hb.relabel,s.cancel]
  refine (swing.sum _ _ _).trans ?_
  refine (sum_le_sum fun Y _ => swing.tensor (ha.nn _ _) (ha.nn _ _) (hb.nn _ _)
    (hb.nn _ _) hq hq').trans_eq ?_
  rw [Matrix.add_apply,mul_add,Matrix.mul_apply,Matrix.mul_apply,← s.balance,← s.balance,
    ← sum_add_distrib]
  exact sum_congr rfl fun Y _ => by rw [he,hf,hb.relabel.tip s,mul_add,add_mul];rfl

end Dilute
