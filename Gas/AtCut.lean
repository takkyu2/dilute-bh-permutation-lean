module

public import Gas.Integrated
public import Gas.Cut
public import Gas.Sandwich

/-!
# Uniform comparison for nonnegative tests on one mesh slice
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β D v t : ℝ} {n : ℕ}

theorem diagonal_warm (g β : ℝ) (X : Config L N) :
    0 < paths L N g β X X := by
  have h : ∃ Y, paths L N g (β/2) X Y ≠ 0 := by
    by_contra! hz
    have hm : (paths L N g (β/2) * paths L N g (-(β/2))) X X = 1 := by
      rw [← paths_add,add_neg_cancel,paths,evolution_zero,Matrix.one_apply_eq]
    simp [Matrix.mul_apply,hz] at hm
  obtain ⟨Y,hY⟩ := h
  conv_rhs => rw [← add_halves β,paths_add,Matrix.mul_apply]
  have he (Z : Config L N) : paths L N g (β/2) X Z * paths L N g (β/2) Z X =
      paths L N g (β/2) X Z ^ 2 := by
    rw [sq, ← transpose_apply (paths L N g (β/2)) X Z,paths_symm]
  simp only [he]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨Y,mem_univ _,sq_pos_of_ne_zero hY⟩

def intensity (A : Raw L N) (X : Config L N) := ∑ π : Perm N, A X (X ∘ π)

theorem diagonal_intensity (A : Raw L N) (F : Config L N → ℝ) :
    circle (diagonal F * A) = ∑ X, F X * intensity A X := by
  rw [circle_diagonal,sum_comm]
  simp only [intensity,mul_sum]

def Dominated (A : Raw L N) (g β : ℝ) : Prop :=
  ∀ F : Config L N → ℝ, (∀ X, 0 ≤ F X) →
    circle (diagonal F * A) ≤ 2 * totalMass L N g β * (positions L N g β).avg F

theorem approx_dom (L N : ℕ) (hg : 0 ≤ g) (hw : 0 < v) (hb : 0 < β) :
    ∀ᶠ n in atTop, Dominated (approx L N g v β n) g β := by
  have h : ∀ᶠ n in atTop, ∀ X,
      intensity (approx L N g v β n) X < 2 * intensity (paths L N g β) X := by
    rw [Filter.eventually_all]
    intro X
    have hp : 0 < intensity (paths L N g β) X :=
      sum_pos' (fun _ _ => (paths_sub hg hb.le).pos _ _) ⟨1,mem_univ _,diagonal_warm g β X⟩
    exact (tendsto_finsetSum (univ : Finset (Perm N)) fun π _ =>
      approx_lim L N hg hw hb X (X ∘ π)).eventually (eventually_lt_nhds
        (show intensity (paths L N g β) X < 2 * intensity (paths L N g β) X by linarith))
  filter_upwards [h] with n hn F hF
  rw [diagonal_intensity]
  refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hn X).le (hF X)).trans_eq ?_
  simp only [mul_left_comm _ (2:ℝ),← mul_sum]
  rw [← diagonal_intensity,circle_eq,norm_eq,positions_avg,diagTrace]
  have := sector_pos L N g β
  field_simp

theorem station_spill (a : Span L n t D) (r : Regime L N g β D)
    (h : Dominated (micro L N g t ^ (n+n+k)) g β) (hv : 0 ≤ v) (m : ℕ) :
    station L N g t n k (spill D (inflation D) g v m) ≤
      2 * totalMass L N g β * (4*D / side L^(m+2)) :=
  (h _ (spill_nn _ _ _ _ _)).trans (mul_le_mul_of_nonneg_left
    ((r.localLaw a.large).spill_bound a.hundred a.dp r.repulsive r.coupling r.strength hv m)
      (mul_nonneg zero_le_two (norm_pos _ _ _ _).le))

end Dilute
