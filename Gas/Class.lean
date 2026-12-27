module

public import Gas.Pinned

/-!
# Conjugacy of the mesh masses including the exceptional measure
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {A D : Raw L N}

def Central (p : Perm N → ℝ) : Prop := ∀ ⦃π σ : Perm N⦄, IsConj π σ → p π = p σ

theorem uniformLabels.central (h : uniformLabels A) : Central (twisted A) := by
  intro π σ hc
  obtain ⟨τ,rfl⟩ := isConj_iff.mp hc
  exact (h.conjugate _ _).symm

theorem uniformLabels.mul (ha : uniformLabels A) (hd : uniformLabels D) :
    uniformLabels (A * D) := by
  intro σ X Y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (Fintype.sum_equiv (rename σ) _ _ fun Z => by rw [rename_apply,ha,hd]).symm

omit [Fintype Ω] in
theorem pair_relabel (c : Ω → Ω → ℝ) (σ : Perm N) (w : Family Ω N) :
    pairSum c (w ∘ σ) = pairSum c w := by
  unfold pairSum
  congr 1
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  simp [σ.injective.eq_iff]

theorem measure_relabel (S : Segment L Ω) {f : Family Ω N → ℝ}
    (hf : ∀ (σ : Perm N) w, f (w ∘ σ) = f w) : uniformLabels (S.measure N f) := by
  intro σ X Y
  rw [Segment.measure_apply,Segment.measure_apply]
  refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) _ _ fun w => ?_).symm
  have hx : S.start (w ∘ σ) = S.start w ∘ σ := rfl
  have hy : S.finish (w ∘ σ) = S.finish w ∘ σ := rfl
  have hv : S.value (w ∘ σ) = S.value w := by
    rw [Segment.value,Segment.value,pair_relabel]
    exact congrArg (· * _) (Equiv.prod_comp σ (fun i => S.w (w i)))
  change _ = f (w ∘ σ) * S.fixed (w ∘ σ) (X ∘ σ) (Y ∘ σ)
  simp only [hf,Segment.fixed,hx,hy,hv,show ∀ U V : Config L N, U ∘ σ = V ∘ σ ↔ U = V from
    fun _ _ => (rename σ).injective.eq_iff]

theorem matrix_relabel (S : Segment L Ω) : uniformLabels (S.matrix N) := by
  rw [← Segment.measure_base]
  exact measure_relabel S (fun _ _ => rfl)

variable {g t B C : ℝ} {n : ℕ}

theorem spill_relabel (m : ℕ) (σ : Perm N) (X : Config L N) :
    spill B C g t m (X ∘ σ) = spill B C g t m X := by
  have h (x : Site L) : cloud g t x (X ∘ σ) = cloud g t x X :=
    congrArg (g * ·) (Equiv.sum_comp σ (fun i => walk L t x (X i)))
  simp only [spill,h]

theorem bad_relabel (hg : 0 ≤ g) (ht : 0 ≤ t) (B : ℝ) (m : ℕ)
    (σ : Perm N) (w : Family (DoubleFilm L n) N) :
    badBlock L N B hg ht n m (w ∘ σ) = badBlock L N B hg ht n m w := by
  let T := two L hg ht n
  have h1 (s : MomentPair n) : moving (w ∘ σ) s = moving w s ∘ σ := rfl
  have h2 (s : MomentPair n) : returning (w ∘ σ) s = returning w s ∘ σ := rfl
  have h3 : T.start (w ∘ σ) = T.start w ∘ σ := rfl
  have h4 : T.finish (w ∘ σ) = T.finish w ∘ σ := rfl
  simp only [T] at h3 h4
  simp only [badBlock,bad,doubleDrain,drain,h1,h2,h3,h4,spill_relabel]

theorem pinned_central (d : Tail D) {f : Family Ω N → ℝ} (hf : ∀ (σ : Perm N) w, f (w ∘ σ) = f w) :
    Central (fun π => pinned S D π f) := ((measure_relabel S hf).mul d.relabel).central

end Dilute
