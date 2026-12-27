module

public import Gas.Correlator

/-!
# Replacing the full projection inside a tagged heat trace
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) {g β D C : ℝ}

theorem bath_stable (v : Config L N → ℝ) : stable e (bath L e *ᵥ v) := by
  intro τ X
  obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective X
  rw [joined_asm,bath,box_right,box_right]
  exact sym_fix _ τ V

theorem column_stable (g β : ℝ) (j : Config L N) :
    stable e ((tagT L e g β).col j) := by
  have h := bath_stable e ((tagT L e g β).col j)
  change stable e ((bath L e * tagT L e g β).col j) at h
  rwa [tagT_bath] at h

theorem stable.mark_stable {v : Config L N → ℝ} (h : stable e v) (f : Config L k → ℝ) :
    stable e (mark e f *ᵥ v) := by
  intro τ X
  have ht : tags e (X ∘ joined e 1 τ) = tags e X := by
    funext i
    simp [tags,joined_left]
  rw [mark_apply,mark_apply,ht,h τ]

theorem tag_sum_mass (L : ℕ) (g β : ℝ) :
    ∑ j, BH.mass ((tagT L e g (β/2)).col j) = tagZ L e g β := by
  have h := ipT_one e g β L
  simp only [ipT_sq,one_mulVec] at h
  exact (div_left_inj₀ (sector_pos _ _ _ _).ne').mp h

theorem selection_cost {f : Config L k → ℝ} (hf : ∀ U, |f U| ≤ C) (g β : ℝ) :
    N * (ipT e g β ((sym L N - tagFlat L e) * mark e f)
      ((sym L N - tagFlat L e) * mark e f) * sectorZ L N g β) ≤
    k * C^2 * ((∑ j, defects ((tagT L e g (β/2)).col j)) + k * tagZ L e g β) := by
  rw [ipT_sq,div_mul_cancel₀ _ (sector_pos _ _ _ _).ne',← tag_sum_mass]
  simp only [← mulVec_mulVec,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  refine (projector_gap e _ ((column_stable e _ _ _).mark_stable e f)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mark_defects e hf _) (Nat.cast_nonneg _)

theorem selection_limit (k : ℕ) (hd : 1 ≤ D) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {L N : ℕ} {g β : ℝ} (e : Slots N k),
    Regime L N g β D → 2*D^4 ≤ side L → β ≤ D*side L^2 → n₀ ≤ N →
    ∀ f : Config L k → ℝ, (∀ U, |f U| ≤ C) →
    ipT e g β ((sym L N - tagFlat L e) * mark e f)
      ((sym L N - tagFlat L e) * mark e f) ≤ ε := by
  let c := (k:ℝ) * C^2
  have hc : 0 ≤ c := by unfold c;positivity
  let δ := ε / (2*(c+1))
  have hp : 0 < δ := by unfold δ;positivity
  have hδ : c*δ ≤ ε/2 := by
    have h : (c+1) * δ = ε/2 := by unfold δ;field_simp
    linarith
  obtain ⟨n,hn⟩ := condensation_limit k hd hp
  obtain ⟨m,hm⟩ := sublinear (B := c*k*tagCost D k) he hδ
  refine ⟨n+m+1,?_⟩
  intro L N g β e a hl hb hN f hf
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hz := sector_pos L N g β
  apply le_of_mul_le_mul_right _ hz
  apply le_of_mul_le_mul_left _ hN'
  refine (selection_cost e hf g β).trans ?_
  have hd' := hn e a hl hb (by omega)
  have hu := a.tag_upper e hl hb
  have h := mul_le_mul_of_nonneg_left (add_le_add hd'
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))) hc
  refine h.trans ?_
  change c * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right (hm N (by omega)) hz.le]

end Dilute
