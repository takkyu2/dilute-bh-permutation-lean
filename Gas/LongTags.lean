module

public import Gas.RouteMean
public import Gas.TagMix

/-!
# The fixed-volume mesh limit and uniform convergence of tag laws in long boxes
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ}

namespace Route

theorem diff_identity (p : Perm N → ℝ) (e : Fin k ↪ Fin N) (ρ : Perm k) (i j : Fin k) :
    (∑ π, p π * diff e ρ i j π) =
      deletedLaw p e (ρ * Equiv.swap i j) - deletedLaw p e ρ := by
  simp only [diff,flag,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,deletedLaw]

theorem scaled_diff (L : ℕ) (g β : ℝ) (e : Fin k ↪ Fin N) (ρ : Perm k) (i j : Fin k) :
    (∑ π, mass L g β π * diff e ρ i j π) =
      totalMass L N g β * (deletedLaw (law L N g β) e (ρ * Equiv.swap i j) -
        deletedLaw (law L N g β) e ρ) := by
  rw [← diff_identity,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_assoc,law,mul_div_cancel₀ _ (norm_pos L N g β).ne']

theorem price_nn (k : ℕ) : 0 ≤ price k := by unfold price;positivity
end Route

variable {D ε : ℝ}
open Route

theorem Trial.centralWing (z : Trial D) : Central (twisted z.totalWing) :=
  ((matrix_relabel z.S).mul (z.U_labels.mul (matrix_relabel z.S))).central

namespace Seed

theorem limit_observable (a : Seed D) (f : Perm a.N → ℝ) :
    Tendsto (fun n => ∑ π, twisted (a.full n) π * f π) atTop
      (𝓝 (∑ π, mass a.L a.g a.β π * f π)) := by
  refine tendsto_finsetSum _ fun π _ => ?_
  rw [mass_eq]
  exact (tendsto_finsetSum univ fun X _ => a.full_limit X (X ∘ π)).mul_const _

theorem limit_norm (a : Seed D) :
    Tendsto (fun n => circle (a.full n)) atTop (𝓝 (totalMass a.L a.N a.g a.β)) := by
  simpa only [totalMass,circle,mul_one] using a.limit_observable (fun _ => 1)

theorem long_step (hd : 0 < D) (hε : 0 < ε) (he : 4*ε ≤ coreRate D) (k : ℕ) :
    ∀ᶠ a in asymptotic D, ∀ (e : Fin k ↪ Fin a.N),
      UniformStep (deletedLaw (law a.L a.N a.g a.β) e) (7*Route.price k*ε) := by
  filter_upwards [Trial.eventually.mp (Brush.trial_bias hd hε he k)] with a ha
  intro e ρ i j _
  let Z := totalMass a.L a.N a.g a.β
  have hp : 0 < Z := norm_pos _ _ _ _
  have h : |∑ π, mass a.L a.g a.β π * Route.diff e ρ i j π| ≤
      Route.price k * ε * (4*Z + 3*Z) := by
    apply le_of_tendsto_of_tendsto (a.limit_observable (Route.diff e ρ i j)).abs
      (((a.limit_norm.const_mul 4).add_const (3*Z)).const_mul (Route.price k * ε))
    filter_upwards [ha] with n hn
    have hh := hn e ρ i j
    rw [central_sum (Trial.mk a n).centralWing,abs_mul,abs_of_pos (order_pos _),
      mul_assoc (order _) (Route.price _),mul_assoc (order _)] at hh
    exact le_of_mul_le_mul_left hh (order_pos _)
  rw [scaled_diff,abs_mul,abs_of_pos hp] at h
  apply le_of_mul_le_mul_left _ hp
  exact h.trans_eq (by ring)

theorem long_tags (hd : 0 < D) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ a in asymptotic D, ∀ (e : Fin k ↪ Fin a.N),
      tv (deletedLaw (law a.L a.N a.g a.β) e) (equally k) < ε := by
  obtain ⟨c,hc,h⟩ := finite_mix k
  have hp := Route.price_nn k
  let δ := min (coreRate D/4) (ε/(1+c*7*Route.price k))
  have hδ : 0 < δ := lt_min (div_pos (Brush.core_pos hd) (by norm_num)) (by positivity)
  have hs : 4*δ ≤ coreRate D := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (min_le_left _ _)
  have hx := (le_div_iff₀ (by positivity : 0 < 1+c*7*Route.price k)).mp
    (show δ ≤ ε/(1+c*7*Route.price k) from min_le_right _ _)
  filter_upwards [long_step hd hδ hs k] with a ha
  intro e
  exact lt_of_le_of_lt (h (by positivity) ((deletedLaw_sum _ e).trans (law_sum _ _ _ _)) (ha e))
    (by linarith only [hδ,hx])

end Seed

end Dilute
