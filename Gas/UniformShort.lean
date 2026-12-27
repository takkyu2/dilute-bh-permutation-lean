module

public import Gas.ColdLimit

/-!
# Uniform comparison of prescribed permutations over the full temperature range
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β D D' ε : ℝ}

theorem Regime.ideal (r : Regime L N g β D) : Regime L N 0 β D :=
  ⟨r.big,le_rfl,r.pos.le,by rw [zero_mul];exact mul_nonneg r.pos.le (side_pos _).le,r.time⟩

theorem Regime.enlarge (r : Regime L N g β D) (hd : D ≤ D') : Regime L N g β D' :=
  ⟨r.big.trans hd,r.repulsive,r.coupling.trans hd,
    r.strength.trans (mul_le_mul_of_nonneg_right hd (side_pos _).le),
    r.time.trans (mul_le_mul_of_nonneg_right hd r.warm.le)⟩

def named (p : Perm N → ℝ) (e : Slots N k) (σ : Perm k) := falling N k * hit p (prescribed e σ)

theorem named_compare (k : ℕ) (hd : 1 ≤ D) (he : 0 < ε) :
    ∃ B : ℝ, ∃ n : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → rho L N ≤ 2 → n ≤ N → B ≤ side L → ∀ σ : Perm k,
    |named (law L N g β) e σ - named (law L N 0 β) e σ| ≤ ε := by
  obtain ⟨j,B,hc⟩ := cold_limit k D (half_pos he)
  let U := max D (j:ℝ)
  have hU : D ≤ U := le_max_left _ _
  obtain ⟨n,hw⟩ := closed_limit k (hd.trans hU) (half_pos he)
  refine ⟨max B (2*U^4),max k n,?_⟩
  intro L N g β e r hρ hn hb σ
  obtain ⟨hk,hn⟩ := max_le_iff.mp hn
  obtain ⟨hB,hL⟩ := max_le_iff.mp hb
  have ht {x y z : ℝ} (h : |x-z| ≤ ε/2) (h' : |y-z| ≤ ε/2) : |x-y| ≤ ε :=
    (abs_sub_le _ z _).trans ((add_le_add h (abs_sub_comm z y ▸ h')).trans_eq (add_halves _))
  by_cases h : (j:ℝ)*side L^2 ≤ β
  · exact ht (hc e r hρ hk hB h σ) (hc e r.ideal hρ hk hB h σ)
  have h' : β ≤ U*side L^2 := (le_of_not_ge h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact ht (hw e (r.enlarge hU) hL h' hn σ) (hw e (r.ideal.enlarge hU) hL h' hn σ)

end Dilute
