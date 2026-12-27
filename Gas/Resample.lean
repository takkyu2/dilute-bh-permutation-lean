module

public import Gas.RewireSelect

/-!
# Every permitted rematching admits a full conditional law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush
variable (p : Brush D) (z : Trial D)

variable (c : z.Point → z.Point) (w : z.Paths) (u : Fin z.N → Bool)

def deal (I : Finset (Fin z.N)) (σ : Perm z.N) (i : Fin z.N) :=
  z.ray (z.S.start w i) (z.S.finish w (σ i)) p.H w Iᶜ

def agree (σ : Perm z.N) := ∀ i, c (z.S.start w (σ i)) = c (z.S.start w i)

variable {p z w c u} {I : Finset (Fin z.N)} {v : z.Paths} {σ : Perm z.N}

theorem Rewire.next (h : p.Rewire z c w I σ v) (hw : I = p.selected z c w u) :
    p.deal z w I σ = p.base z c v u := by
  funext i x
  have he : (∑ j ∈ Iᶜ, z.S.cost x (v j)) = ∑ j ∈ Iᶜ, z.S.cost x (w j) :=
    sum_congr rfl fun j hj => by rw [h.fixed j (mem_compl.mp hj)]
  rw [deal,base,h.source,h.target,← h.equal hw,Function.comp_apply,ray,ray,he]

theorem support (hs : Within σ I) (hc : agree z c w σ) {r : z.Paths}
    (hu : ∀ i ∈ I, z.S.src (r i) = z.S.start w i ∧
      z.S.dst (r i) = z.S.finish w (σ i) ∧ z.motion (r i) ≤ p.H*z.h) :
    p.Rewire z c w I σ (patch I r w) where
  within := hs
  focus := hc
  fixed i hi := patch_no hi _ _
  source := by
    funext i
    change z.S.src (patch I r w i) = _
    by_cases hi : i ∈ I
    · rw [patch_yes hi];exact (hu i hi).1
    rw [patch_no hi];rfl
  target := by
    funext i
    change z.S.dst (patch I r w i) = z.S.finish w (σ i)
    by_cases hi : i ∈ I
    · rw [patch_yes hi];exact (hu i hi).2.1
    rw [patch_no hi,hs i hi];rfl
  motion i hi := by rw [patch_yes hi];exact (hu i hi).2.2

theorem from_weight (hs : Within σ I) (hc : agree z c w σ) {r : z.Paths}
    (hr : weight z.S.cost (p.deal z w I σ) I r ≠ 0) : p.Rewire z c w I σ (patch I r w) := by
  apply support hs hc
  intro i hi
  apply z.ray_support (w:=w) (F:=Iᶜ)
  intro h
  exact hr (by rw [Marks.weight,prod_eq_zero hi (show p.deal z w I σ i (r i) = 0 from h),zero_mul])

theorem rematchable (a : p.Ready z) (hw : I = p.selected z c w u)
    (hs : Within σ I) (hc : agree z c w σ) : ∃ v, p.Rewire z c w I σ v := by
  have hf : p.fits z c w u I := hw.symm ▸ p.accepted z c w u
  have he (i : Fin z.N) : ∃ x, i ∈ I → p.deal z w I σ i x ≠ 0 := by
    by_cases hi : i ∈ I
    · have hu := hf i hi
      have hv := hf _ (hs.mem hi)
      have hx : separation (z.S.start w i) (z.S.finish w (σ i)) ≤ 2*p.R*z.h := by
        apply le_trans (sep_triangle _ (c (z.S.start w i)) _)
        rw [sep_symm]
        have hh := hv.2.1 true
        rw [hc i] at hh
        exact (add_le_add (hu.2.1 false) hh).trans_eq (by ring)
      have hp : 0 < ∑ x, p.deal z w I σ i x :=
        (rayFloor_pos _ _ _).trans_le (a.fine.ray_lower (by linarith only [p.hr])
          hx p.motion p.hm.le w Iᶜ (hu.2.2.2 false) (hv.2.2.2 true))
      by_contra! hn
      exact hp.ne' (sum_eq_zero fun x _ => (hn x).2)
    exact ⟨w i,fun h => (hi h).elim⟩
  choose r hr using he
  exact ⟨_,support (p:=p) (r:=r) hs hc (fun i hi => z.ray_support (hr i hi))⟩

theorem Ready.full (a : p.Ready z) (hw : I = p.selected z c w u)
    (hs : Within σ I) (hc : agree z c w σ) : 0 < partition z.S.cost (p.deal z w I σ) I := by
  obtain ⟨v,h⟩ := rematchable a hw hs hc
  rw [h.next hw,h.equal hw]
  exact (p.data z c v u a).normal_pos

end Brush

end Dilute
