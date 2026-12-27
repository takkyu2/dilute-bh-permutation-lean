module

public import Gas.Exposure

/-!
# Canonical position law and arbitrary products on subsets
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β D C : ℝ}

theorem mass_half (L N : ℕ) (g β : ℝ) :
    (∑ X, ∑ m : Fock L N, halfCol g β 0 m X ^ 2) = sectorZ L N g β := by
  rw [sum_comm]
  simpa only [diagTrace,closure,diagonal_one,Matrix.one_mul,one_mul,sectorZ,total,bare,
    (paths_acts L N g β).stamp] using (trace_halfCols (fun _ : Config L N => 1) g β).symm

def positions (L N : ℕ) (g β : ℝ) : Law (Config L N) where
  pm X := (∑ m : Fock L N, halfCol g β 0 m X ^ 2) / sectorZ L N g β
  nn _ := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sector_pos _ _ _ _).le
  mass := by
    rw [← sum_div,mass_half,div_self (sector_pos _ _ _ _).ne']

theorem positions_avg (g β : ℝ) (F : Config L N → ℝ) :
    (positions L N g β).avg F = diagTrace (paths L N g β) F / sectorZ L N g β := by
  rw [trace_halfCols,sum_comm (s := (univ : Finset (Fock L N)))]
  simp only [Law.avg,positions,← mul_div_assoc,mul_sum,← sum_div]

structure Local (p : Law (Config L N)) (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ (I : Finset (Fin N)) (f : Fin N → Site L → ℝ), (∀ i x, 0 ≤ f i x) →
    (p.avg fun X => ∏ i ∈ I, f i (X i)) ≤ 2 * ∏ i ∈ I, (C / volume L * ∑ x, f i x)

theorem enumerate (I : Finset (Fin N)) :
    ∃ u : Fin I.card → Fin N, Function.Injective u ∧
      ∀ f : Fin N → ℝ, (∏ i ∈ I, f i) = ∏ j, f (u j) := by
  let v := I.equivFin.symm
  refine ⟨fun i => (v i).val, Subtype.val_injective.comp v.injective,fun f => ?_⟩
  rw [← prod_attach]
  exact (Equiv.prod_comp v (fun i => f i.val)).symm

theorem Regime.localLaw (a : Regime L N g β D) (hl : 2*D^4 ≤ side L) :
    Local (Dilute.positions L N g β) (inflation D) := by
  constructor
  · apply one_le_mul_of_one_le_of_one_le
    · exact one_le_pow₀ (one_le_pow₀ (by linarith [a.d1]))
    exact Real.one_le_exp (by have := a.pos;positivity)
  intro I f hf
  obtain ⟨u,hu,he⟩ := enumerate I
  simp only [he]
  have hh := a.positions hl hu (fun X => ∏ i, f (u i) (X i))
    (fun _ => prod_nonneg fun _ _ => hf _ _)
  simp only [Function.comp_apply,← Fintype.prod_sum
    (κ := fun _ : Fin I.card => Site L) (fun i x => f (u i) x)] at hh
  rw [positions_avg, div_le_iff₀ (sector_pos _ _ _ _),prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]
  exact hh.trans_eq (by ring)

end Dilute
