module

public import Gas.WinterBound
public import Gas.TagMix

/-!
# Iteration for every finite box including bounded populations and the zero-temperature limit
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M n k : ℕ} {g β t G ε : ℝ}
namespace Winter

def rate (M : ℕ) (G : ℝ) := 1 - (cost M G)⁻¹

theorem cost_one (M : ℕ) (G : ℝ) : 1 ≤ cost M G := le_max_left _ _
theorem rate_nn (M : ℕ) (G : ℝ) : 0 ≤ rate M G :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (cost_one M G))
theorem rate_lt (M : ℕ) (G : ℝ) : rate M G < 1 :=
  sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le (cost_one M G)))

theorem block (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (s : Switch N) :
    swingMat s (rate M G) (paths L N g (side L^2)) = 0 := by
  ext X Y
  have h := ratio hg hG hm s X (Y ∘ s.flip)
  rw [s.cancel] at h
  have b := paths_sub (N:=N) (L:=L) hg (sq_nonneg (side L))
  have he := swing.clipped (cost_one M G) (b.pos X Y) (b.pos X (Y ∘ s.flip)) le_rfl le_rfl
    (by rw [add_zero];exact ratio hg hG hm s X Y) (by rw [add_zero];exact h)
  rw [zero_add] at he
  exact le_antisymm he (swing.nn _ _ _)

theorem decay (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (s : Switch N) (j : ℕ)
    (hj : j*side L^2 < β) : swingMat s (rate M G ^ j) (paths L N g β) = 0 := by
  induction j generalizing β with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hj
    have b := paths_sub (N:=N) (L:=L) hg hj.le
    ext X Y
    rw [pow_zero,swingMat,of_apply,Matrix.zero_apply]
    exact swing.one (b.pos _ _) (b.pos _ _)
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    have h0 := pow_pos (side_pos L) 2
    have he := lt_sub_iff_add_lt.mpr hj
    have ht : 0 < β-side L^2 := lt_of_le_of_lt (by positivity) he
    have a : Tail (paths L N g (side L^2)) := ⟨paths_relabel hg h0,(paths_sub hg h0.le).pos⟩
    have b : Tail (paths L N g (β-side L^2)) := ⟨paths_relabel hg ht,(paths_sub hg ht.le).pos⟩
    rw [pow_succ',show paths L N g β = paths L N g (side L^2) * paths L N g (β-side L^2) by
      rw [← paths_add,add_sub_cancel]]
    ext X Y
    apply le_antisymm _ (swingMat_nn _ _ _ _ _)
    apply le_trans (swingMat_mul s a b (rate_nn M G) (rate_lt M G).le _ X Y)
    rw [block hg hG hm,ih he,Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.zero_apply]

theorem contraction (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (j : ℕ)
    (hj : j*side L^2 < β) (s : Switch N) : (∑ π, |law L N g β (π*s.flip) - law L N g β π|) ≤
      2*rate M G^j := by
  have hπ (π : Perm N) : |law L N g β (π*s.flip) - law L N g β π| ≤
      rate M G^j * (law L N g β π + law L N g β (π*s.flip)) := by
    have hv := (swing.sum (rate M G^j) (fun X => paths L N g β X (X ∘ π))
      (fun X => paths L N g β X ((X ∘ π) ∘ s.flip)))
    change swing _ (twisted _ π) (twisted _ (π*s.flip)) ≤ ∑ X,
      swingMat s (rate M G^j) (paths L N g β) X (X ∘ π) at hv
    rw [decay hg hG hm s j hj] at hv
    simp only [Matrix.zero_apply,sum_const_zero] at hv
    have hh := (swing.base _ _ _).trans (add_le_of_nonpos_right hv)
    rw [abs_sub_comm,law,law,← sub_div,abs_div,abs_of_pos (norm_pos _ _ _ _),← add_div,
      ← mul_div_assoc]
    rw [mass_eq,mass_eq]
    exact div_le_div_of_nonneg_right hh (norm_pos _ _ _ _).le
  apply (sum_le_sum fun π _ => hπ π).trans
  rw [← mul_sum,sum_add_distrib,show (∑ π, law L N g β (π*s.flip)) = ∑ π, law L N g β π from
    Equiv.sum_comp (Equiv.mulRight s.flip) _,law_sum]
  linarith

end Winter

end Dilute
