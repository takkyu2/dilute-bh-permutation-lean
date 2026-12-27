module

public import Gas.Sandwich
public import Gas.Polar

/-!
# Tagged positions cost one inverse volume per fixed site
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} (e : Slots N k) {g β D s b : ℝ}

theorem paths_small (hg : 0 ≤ g) (hs : 0 < s) (hb : ∀ x y, walk L s x y ≤ b)
    (X Y : Config L N) : paths L N g s X Y ≤ b^k * paths L (N-k) g s (rest e X) (rest e Y) := by
  refine (paths_drop e hg hs X Y).trans (mul_le_mul_of_nonneg_right ?_
    ((paths_sub hg hs.le).pos _ _))
  simpa only [liftAll,tens,of_apply,prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod₀
    (s := univ) (f := fun i => walk L s (tags e X i) (tags e Y i))
    (fun _ _ => walk_nonneg hs.le _ _) (g := fun _ => b) (fun _ _ => hb _ _)

theorem paths_midpoint (hg : 0 ≤ g) (hs : 0 < s) (hb : ∀ x y, walk L s x y ≤ b)
    (F : Config L k → ℝ) (hf : ∀ x, 0 ≤ F x) (X Z : Config L N) :
    (paths L N g s * diagonal (F ∘ tags e) * paths L N g s) X Z ≤
      ((b^2 * volume L)^k * ∑ x, F x) *
        ((forget L e)ᵀ * paths L (N-k) g (s+s) * forget L e) X Z := by
  let U := paths L (N-k) g s
  let h := fun Y => U (rest e X) Y * U Y (rest e Z)
  rw [Matrix.mul_apply,forget_entry]
  calc
    _ ≤ ∑ Y : Config L N, (b^k)^2 * (F (tags e Y) * h (rest e Y)) := by
      refine sum_le_sum fun Y _ => ?_
      rw [mul_diagonal,Function.comp_apply]
      have hn := (paths_sub (L := L) (N := N) hg hs.le).pos
      have h1 := paths_small e hg hs hb X Y
      have h2 := paths_small e hg hs hb Y Z
      refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (hf _)) h2
        (hn _ _) (mul_nonneg ((hn _ _).trans h1) (hf _))).trans_eq ?_
      unfold h U;ring
    _ = _ := by
      rw [← mul_sum,sum_split]
      have he : ∑ y, h y = paths L (N-k) g (s+s) (rest e X) (rest e Z) := by
        rw [paths_add,Matrix.mul_apply]
      have hv := volume_pos L
      rw [he,mul_pow,pow_right_comm b]
      field_simp

end Dilute
