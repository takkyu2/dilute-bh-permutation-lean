module

public import Gas.ModeTail

/-!
# Finite collections of closed, named cycles at bounded diffusion ratios
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

/-- The normalization on the right is the unnormalized free twisted trace on
exactly k particles. This is uniform in the choice of names and their permutation. -/
theorem closed_limit (k : ℕ) {D ε : ℝ} (hd : 1 ≤ D) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → 2*D^4 ≤ side L → β ≤ D*side L^2 → n₀ ≤ N →
    ∀ σ : Perm k, |order N / order (N-k) *
      (∑ π : Perm N, if prescribed e σ π then law L N g β π else 0) -
      mass L 0 β σ| ≤ ε := by
  let B := 2*((6*D)^3)^k + 2*D^2*tagCost D k
  have ht : 0 < tagCost D k := zero_lt_one.trans_le (tagCost_one hd k)
  have hd' := zero_lt_one.trans_le hd
  have hB : 0 < B := by unfold B;positivity
  let R := B / ε
  have hr : 0 < R := div_pos hB he
  obtain ⟨n,hn⟩ := entry_limit k hd hr.le (div_pos (Real.exp_pos (-R)) hr)
  refine ⟨n,?_⟩
  intro L N g β e a hl hb hN σ
  obtain ⟨s⟩ := spectrum_exists L k
  rw [specified_trace]
  apply le_of_mul_le_mul_left _ hr
  refine (sum_tail s σ a.warm.le hr fun i h =>
    hn e a hl hb hN _ _ _ (s.en_nn i) h (s.phi_eigen i) (s.shift_eigen σ i)
      (s.phi_norm i) (s.shift_norm σ i)).trans ?_
  rw [show R*ε=B from div_mul_cancel₀ _ he.ne']
  exact add_le_add (mul_le_mul_of_nonneg_left (s.half_cap a.warm hd a.half_time) zero_le_two)
    (a.tag_scaled e hl hb)

end Dilute
