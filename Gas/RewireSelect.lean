module

public import Gas.Rewire

/-!
# Invariance of the maximal selection under a new matching and new paths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush
namespace Rewire
variable {p : Brush D} {z : Trial D} {c : z.Point → z.Point} {w v : z.Paths}
variable {I J T : Finset (Fin z.N)} {σ : Perm z.N} {u : Fin z.N → Bool}
variable (h : p.Rewire z c w I σ v)
include h

theorem preserve (hi : I ⊆ J) (hf : p.fits z c w u J) : p.fits z c v u J := by
  have ha : ∀ i ∈ I, p.active z w u i := fun _ hk => (hf _ (hi hk)).1.1
  have hu (i) (he : p.active z w u i) (b) : p.active z w u (action b σ i) := by
    by_cases hk : i ∈ I
    · exact ha _ ((h.moves b).mem hk)
    rwa [h.moves b i hk]
  intro i hj
  have hh (b) := hf _ (((h.moves b).mono hi).mem hj)
  refine ⟨⟨(h.active_at ha i).mpr (hf i hj).1.1,?_⟩,?_,?_,?_⟩
  · intro j h' ne b
    rw [h.tips]
    exact (hh b).1.2 _ (hu _ ((h.active_at ha j).mp h') b) ((action b σ).injective.ne ne) b
  · intro b
    rw [h.tips,← h.center b]
    exact (hh b).2.1 b
  · by_cases hk : i ∈ I
    · exact h.motion _ hk
    rw [h.fixed _ hk]
    exact (hf i hj).2.2.1
  intro b
  rw [h.outside hi,h.tips]
  exact (hh b).2.2.2 b

theorem equal (hw : I = p.selected z c w u) : I = p.selected z c v u := by
  have he : p.fits z c w u I := hw.symm ▸ p.accepted z c w u
  have ht := p.maximal z c v u (h.preserve Subset.rfl he)
  have hb := h.back fun _ hi => (he _ hi).2.2.1
  exact Subset.antisymm ht (hw.symm ▸
    p.maximal z c w u (hb.preserve ht (p.accepted z c v u)))

theorem residual (hw : I = p.selected z c w u) (ht : Within σ T)
    (a : p.Ready z) :
    (p.data z c w u a).term T = (p.data z c v u a).term T := by
  have hv := h.equal hw
  change (4*p.budget)^T.card *
    partialZ z.S.cost (4*p.budget) (p.base z c w u) (p.selected z c w u \ T) =
    (4*p.budget)^T.card *
    partialZ z.S.cost (4*p.budget) (p.base z c v u) (p.selected z c v u \ T)
  rw [← hw,← hv]
  refine congrArg (_ * ·) (partial_congr _ _ fun i hi => ?_)
  funext x
  rw [base,base,h.source,h.target,Function.comp_apply,ht i (mem_sdiff.mp hi).2,← hw,← hv]
  have he : (∑ j ∈ Iᶜ, z.S.cost x (v j)) = ∑ j ∈ Iᶜ, z.S.cost x (w j) :=
    sum_congr rfl fun j hj => by rw [h.fixed j (mem_compl.mp hj)]
  rw [ray,ray,he]

end Rewire
end Brush

end Dilute
