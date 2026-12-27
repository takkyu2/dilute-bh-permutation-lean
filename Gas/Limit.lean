module

public import Gas.MeshBound
public import Gas.Clock

/-!
# Passing through the fixed-volume time limit
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {A : ℕ → Raw L N} {B : Raw L N}

theorem circle_lim (h : MatLimit A B) :
    Tendsto (fun n => circle (A n)) atTop (𝓝 (circle B)) :=
  tendsto_finsetSum univ fun _ _ => tendsto_finsetSum univ fun _ _ => h _ _

theorem joint_lim (h : MatLimit A B) (i j : Fin N) :
    Tendsto (fun n => joint (A n) i j) atTop (𝓝 (joint B i j)) := by
  apply tendsto_finsetSum univ
  intro π _
  by_cases hp : π.SameCycle i j
  · simp only [hp,ite_true]
    exact tendsto_finsetSum univ fun _ _ => h _ _
  simp only [hp,ite_false]
  exact tendsto_const_nhds

def slack (D B : Raw L N) :=
  ∑ π : Perm N, ∑ X, (N:ℝ)^2 * |D X (X ∘ π) - B X (X ∘ π)|

theorem slack_lim (h : MatLimit A B) :
    Tendsto (fun n => slack (A n) B) atTop (𝓝 0) := by
  have h' := tendsto_finsetSum (univ : Finset (Perm N)) fun π _ =>
    tendsto_finsetSum univ fun X _ => (((h X (X ∘ π)).sub_const (B X (X ∘ π))).abs).const_mul
      ((N:ℝ)^2)
  simpa [slack] using h'

variable {g t β : ℝ} {n : ℕ}

theorem Half.slack (a : Half L n t) (D B : Raw L N) :
    circle (diagonal (diagonalFee n t) * D) ≤
      circle (diagonal (diagonalFee n t) * B) + Dilute.slack D B := by
  rw [circle_diagonal,circle_diagonal,Dilute.slack,← sum_add_distrib]
  apply sum_le_sum
  intro π _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro X _
  rw [← sub_le_iff_le_add', ← mul_sub]
  have hn : 0 ≤ diagonalFee n t X :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => green_nn _ a.pos.le _ _
  have he : diagonalFee n t X ≤ (N:ℝ)^2 := by
    refine (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
      fun j _ => a.green_le (X i) (X j)).trans_eq ?_
    simp [sq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans
    (mul_le_mul_of_nonneg_right he (abs_nonneg _))

theorem Half.bound (a : Half L n t) (hg : 0 ≤ g) (hβ : side L^2 ≤ β) (D : Raw L N) :
    circle (diagonal (diagonalFee n t) * D) ≤
      totalMass L N g β * budget L N g + Dilute.slack D (paths L N g β) := by
  refine (a.slack _ _).trans (add_le_add_left ?_ _)
  rw [circle_eq,norm_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.avg N hg hβ) (order_pos _).le

theorem circle_mass (L N : ℕ) (g β : ℝ) :
    circle (paths L N g β) = totalMass L N g β := by
  simp only [circle,twisted,totalMass,mass_eq]

theorem joint_mass (L : ℕ) (g β : ℝ) (i j : Fin N) :
    joint (paths L N g β) i j = pairProb L g β i j * totalMass L N g β := by
  rw [pairProb,sum_mul]
  refine sum_congr rfl fun π _ => ?_
  simp [law,ite_mul,div_mul_cancel₀ _ (norm_pos _ _ _ _).ne',mass_eq,twisted]

theorem continuous_join (hL : 16 ≤ side L) (hg : 0 ≤ g) (hβ : side L^2 ≤ β)
    {i j : Fin N} (ne : i ≠ j) (r : ℝ) :
    N * (1+r-0.02-2.02*g) ≤ N * (Real.exp r * (2 * pairProb L g β i j)) +
      4.04 * g * budget L N g := by
  let u := side L^2 / 2
  have hs := side_pos L
  have hu : 0 < u := by unfold u; positivity
  have hb : 2*u ≤ β := by unfold u; linarith
  have h := approx_lim L N hg hu (lt_of_lt_of_le (by positivity) hb)
  let M := approx L N g u β
  let T := totalMass L N g β
  let b := budget L N g
  have hx : ∀ᶠ n in atTop, N * ((1+r-0.02-2.02*g) * circle (M n)) ≤
      N * (Real.exp r * (2 * joint (M n) i j)) +
        4.04 * g * (T*b + slack (M n) (paths L N g β)) := by
    filter_upwards [half_eventual hL,eventually_gt_atTop 0] with n a hn
    have hc := a.joined hg (steps u β n - (n+n)) ne r
    dsimp only at hc
    rw [Nat.add_sub_of_le (steps_ge hu hb hn)] at hc
    exact hc.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (a.bound hg hβ _) (by positivity)) _)
  have hh := le_of_tendsto_of_tendsto
    (((circle_lim h).const_mul (1+r-0.02-2.02*g)).const_mul (N:ℝ))
    (((((joint_lim h i j).const_mul 2).const_mul (Real.exp r)).const_mul (N:ℝ)).add
      (((slack_lim h).const_add (T*b)).const_mul (4.04*g))) hx
  rw [circle_mass,joint_mass,add_zero] at hh
  apply le_of_mul_le_mul_right _ (norm_pos L N g β)
  dsimp only [T,b] at hh
  linarith only [hh]

end Dilute
