module

public import Gas.MarkWings

/-!
# Changing eligible bridges without changing the active pool
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def Within (σ : Perm N) (I : Finset (Fin N)) := ∀ i, i ∉ I → σ i = i

namespace Within
variable {σ : Perm N} {I J : Finset (Fin N)}
theorem mono (h : Within σ I) (hs : I ⊆ J) : Within σ J :=
  fun i hi => h i (fun hj => hi (hs hj))

theorem mem (h : Within σ I) {i} (hi : i ∈ I) : σ i ∈ I := by
  by_contra hn
  exact hn ((σ.injective (h _ hn)).symm ▸ hi)

theorem back (h : Within σ I) : Within σ.symm I := fun i hi =>
  σ.symm_apply_eq.mpr (h i hi).symm

theorem both (h : Within σ I) (i) : σ i ∈ I ↔ i ∈ I :=
  ⟨fun hi => by simpa using h.back.mem hi,fun hi => h.mem hi⟩
end Within

theorem crowd_reindex (σ : Perm N) (X : Config L N) (d J : ℝ) (x : Site L) :
    crowded (X ∘ σ) d J x ↔ crowded X d J x := by
  simp only [crowded,census,← sum_flag,Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => flag (separation x (X i) ≤ d))]

variable {D : ℝ}
open Trial Marks
namespace Brush
variable (p : Brush D) (z : Trial D)
variable (c : z.Point → z.Point) (w : z.Paths)

def action (b : Bool) (σ : Perm N) : Perm N := if b then σ else 1

structure Rewire (I : Finset (Fin z.N)) (σ : Perm z.N) (v : z.Paths) : Prop where
  within : Within σ I
  focus : ∀ i, c (z.S.start w (σ i)) = c (z.S.start w i)
  fixed : ∀ i, i ∉ I → v i = w i
  source : z.S.start v = z.S.start w
  target : z.S.finish v = z.S.finish w ∘ σ
  motion : ∀ i ∈ I, z.motion (v i) ≤ p.H * z.h

namespace Rewire
variable {p z c w} {I J : Finset (Fin z.N)} {σ : Perm z.N} {v : z.Paths}
variable (h : p.Rewire z c w I σ v)
include h

theorem back (hm : ∀ i ∈ I, z.motion (w i) ≤ p.H * z.h) : p.Rewire z c v I σ.symm w where
  within := h.within.back
  focus i := by rw [h.source,← h.focus (σ.symm i),Equiv.apply_symm_apply]
  fixed i hi := (h.fixed _ hi).symm
  source := h.source.symm
  target := by rw [h.target];funext i;simp
  motion := hm

theorem tips (b : Bool) : z.tips b v = z.tips b w ∘ action b σ := by
  cases b
  · exact h.source
  exact h.target

theorem moves (b : Bool) : Within (action b σ) I := by
  cases b
  · exact fun i _ => rfl
  exact h.within

theorem center (b : Bool) (i) :
    c (z.S.start w (action b σ i)) = c (z.S.start v i) := by
  rw [h.source]
  cases b
  · rfl
  exact h.focus i

theorem outside (hj : I ⊆ J) (b : Bool) (x) :
    z.externalPrice b x v Jᶜ = z.externalPrice b x w Jᶜ :=
  sum_congr rfl fun i hi => by rw [h.fixed i fun hm => mem_compl.mp hi (hj hm)]

theorem active_at {u : Fin z.N → Bool} (hi : ∀ i ∈ I, p.active z w u i)
    (i) : p.active z v u i ↔ p.active z w u i := by
  have ha (b) : crowded (z.tips b v) (z.spacing p.K) p.J (z.tips b v i) ↔
      crowded (z.tips b w) (z.spacing p.K) p.J (z.tips b w (action b σ i)) := by
    rw [h.tips,crowd_reindex]
    rfl
  by_cases hm : i ∈ I
  · exact iff_of_true ⟨fun b => fun hb => (hi _ ((h.moves b).mem hm)).1 b ((ha b).mp hb),
      (hi i hm).2⟩ (hi i hm)
  simp only [active,loose,ha,fun b => h.moves b i hm]

end Rewire
end Brush

end Dilute
