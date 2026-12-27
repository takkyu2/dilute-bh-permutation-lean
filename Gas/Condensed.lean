module

public import Gas.Entropy

/-!
# Complete condensation, uniformly with finitely many distinguished labels

The bath has size N-k, but depletion counts excitations of all N particles.
The bound on the box size and the two bounds on time are independent of ε.
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} {g β D M : ℝ} (e : Slots N k)

def defects (v : Config L N → ℝ) := ∑ i, v ⬝ᵥ excited L i *ᵥ v

theorem sum_defects {ι : Type} [Fintype ι] (v : ι → Config L N → ℝ) (Z : ℝ) :
    (∑ j, defects (v j)) / Z = depletion v Z := by
  simp only [defects,depletion,form,← sum_div]
  rw [sum_comm]

theorem Regime.meso (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) (hb : β ≤ D*side L^2)
    (ht : 2*reach D (localCost D k) ≤ M) :
    (∑ j, defects ((tagT L e g (β/2)).col j)) / tagZ L e g β ≤
    dilution D (localCost D k) / M * N +
      6*M*offset D M (D*traceAllowance (D*M^2) k) 0 := by
  have b : Tuned D (localCost D k) M := ⟨a.d1,a.localCost_two hl k,ht⟩
  have := a.pos
  rw [sum_defects]
  exact (tag_ensemble e a.repulsive a.warm.le L).condensation (a.named_local e hl hb)
    a b (Nat.add_zero N) (mul_nonneg a.pos.le (traceAllowance_nn (by positivity) _)) (a.entropic e b.m1)

theorem sublinear {A B ε : ℝ} (he : 0 < ε) (ha : A ≤ ε/2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A*n+B ≤ ε*n := by
  obtain ⟨n₀,hn⟩ := exists_nat_gt (2*B/ε)
  refine ⟨n₀,fun n h => ?_⟩
  have h' := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr h))
  linarith only [h',mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)]


theorem condensation_limit (k : ℕ) (hd : 1 ≤ D) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → 2*D^4 ≤ side L → β ≤ D*side L^2 → n₀ ≤ N →
    ∑ j, defects ((tagT L e g (β/2)).col j) ≤ ε*N*sectorZ L N g β := by
  have hp : 0 < tagCost D k := zero_lt_one.trans_le (tagCost_one hd _)
  let c := localCost D k
  let δ := ε/tagCost D k
  have hδ := div_pos he hp
  let M := max 1 (max (2*reach D c) (2*dilution D c/δ))
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have ht : 2*reach D c ≤ M := le_max_of_le_right (le_max_left _ _)
  have ha : dilution D c/M ≤ δ/2 := by
    have h : 2*dilution D c/δ ≤ M := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ hm]
    linarith only [(div_le_iff₀ hδ).mp h]
  obtain ⟨n₀,hn⟩ := sublinear (B := 6*M*offset D M (D*traceAllowance (D*M^2) k) 0) hδ ha
  refine ⟨n₀,?_⟩
  intro L N g β e a hl hb hN
  have hh := (div_le_iff₀ (tag_pos e L g β)).mp ((a.meso e hl hb ht).trans (hn N hN))
  refine hh.trans ((mul_le_mul_of_nonneg_left (a.tag_upper e hl hb)
    (mul_nonneg hδ.le (Nat.cast_nonneg N))).trans_eq ?_)
  field_simp

end Dilute
