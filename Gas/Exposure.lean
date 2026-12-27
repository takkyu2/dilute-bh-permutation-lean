module

public import Gas.Marginal

/-!
# Ordered positions and product tests
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {k : ℕ} {g β D : ℝ}

theorem slot_extension {f : Fin k → Fin N} (hf : Function.Injective f) :
    ∃ e : Slots N k, ∀ i, e (.inl i) = f i := by
  let p (j : Fin N) := j ∈ Set.range f
  let a := Equiv.ofInjective f hf
  let b : Fin (N-k) ≃ { j // ¬ p j } :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl,← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin])).symm
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl p),fun i => rfl⟩

theorem Regime.positions (a : Regime L N g β D) (hl : 2*D^4 ≤ side L)
    {f : Fin k → Fin N} (hf : Function.Injective f) (F : Config L k → ℝ) (hF : ∀ x, 0 ≤ F x) :
    diagTrace (paths L N g β) (fun X => F (X ∘ f)) ≤
      2 * sectorZ L N g β * ((inflation D/volume L)^k * ∑ x, F x) := by
  obtain ⟨e,he⟩ := slot_extension hf
  have h : tags e = (fun X : Config L N => X ∘ f) := by
    funext X i
    simp [tags,he]
  simpa only [h,Function.comp_def] using a.marginal hl e F hF

end Dilute
