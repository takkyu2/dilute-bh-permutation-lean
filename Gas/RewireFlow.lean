module

public import Gas.Balance

/-!
# Normalized forward and reverse flows exchanging selected bridges
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush.Ready
variable {p : Brush D} {z : Trial D}
variable (a : p.Ready z) (c : z.Point → z.Point) (u : Fin z.N → Bool)
variable {T I : Finset (Fin z.N)} {σ : Perm z.N}

def flow (T : Finset (Fin z.N)) (σ : Perm z.N) (I : Finset (Fin z.N)) (w r : z.Paths) :=
  if I = p.selected z c w u ∧ T ⊆ I ∧ agree z c w σ then
    z.S.value w * Marks.weight z.S.cost (p.deal z w I σ) I r *
      (p.data z c w u a).term T /
      ((p.data z c w u a).normal * partition z.S.cost (p.deal z w I σ) I)
  else 0

theorem outflow (hs : Within σ T) (w : z.Paths) :
    (∑ I, uniformSum I (a.flow c u T σ I w)) =
      z.S.value w * (p.data z c w u a).law.pm T * flag (agree z c w σ) := by
  let J := p.selected z c w u
  let b := p.data z c w u a
  rw [sum_eq_single J]
  · by_cases h : T ⊆ J ∧ agree z c w σ
    · have hp := a.full (c:=c) (u:=u) (w:=w) (I:=J) rfl (hs.mono h.1) h.2
      have hh (r) : a.flow c u T σ J w r =
          (z.S.value w * b.term T / (b.normal * partition z.S.cost (p.deal z w J σ) J)) *
          Marks.weight z.S.cost (p.deal z w J σ) J r := by
        rw [flow,ite_eq_left (show J = _ ∧ _ ∧ _ from ⟨rfl,h⟩)]
        ring
      have he : b.law.pm T = b.term T / b.normal :=
        ite_eq_left (show T ⊆ b.I from h.1)
      rw [uniformSum,show (p.data z c w u a).law.pm T = _ from he,flag,ite_eq_left h.2,mul_one]
      simp_rw [hh,← mul_sum]
      rw [mul_left_comm]
      let A := partition z.S.cost (p.deal z w J σ) J
      change z.S.value w * b.term T / (b.normal * A) * A = _
      have ha : A ≠ 0 := hp.ne'
      have hb := b.normal_pos
      field_simp
    by_cases he : agree z c w σ
    · have ht : ¬T ⊆ J := fun hh => h ⟨hh,he⟩
      change ¬T ⊆ p.selected z c w u at ht
      simp [flow,uniformSum,GasData.law,data,ht,J]
    simp [uniformSum,flow,he,flag]
  · intro I _ hi
    simp [uniformSum,flow,show I ≠ p.selected z c w u from hi]
  simp

theorem flowing (hs : Within σ T) {w r : z.Paths} (he : a.flow c u T σ I w r ≠ 0) :
    I = p.selected z c w u ∧ T ⊆ I ∧ p.Rewire z c w I σ (patch I r w) := by
  rw [flow] at he
  split at he
  next h =>
    exact ⟨h.1,h.2.1,from_weight (hs.mono h.2.1) h.2.2 (fun hh => he (by simp [hh]))⟩
  contradiction

theorem reverse_nonzero (hs : Within σ T) {w r : z.Paths} (he : a.flow c u T σ I w r ≠ 0) :
    a.flow c u T σ I w r = a.flow c u T σ.symm I (patch I r w) (patch I w r) := by
  obtain ⟨hw,ht,h⟩ := a.flowing c u hs he
  have hv := h.equal hw
  have hb := h.back fun _ hi => (p.accepted z c w u _ (hw ▸ hi)).2.2.1
  have hf : partition z.S.cost (p.deal z w I σ) I = (p.data z c (patch I r w) u a).normal := by
    rw [h.next hw]
    change _ = partition z.S.cost _ (p.selected z c (patch I r w) u)
    rw [← hv]
    rfl
  have hg : partition z.S.cost (p.deal z (patch I r w) I σ.symm) I =
      (p.data z c w u a).normal := by
    rw [hb.next hv]
    change _ = partition z.S.cost _ (p.selected z c w u)
    rw [← hw]
    rfl
  rw [flow,flow,ite_eq_left ⟨hw,ht,h.focus⟩,ite_eq_left ⟨hv,ht,hb.focus⟩,
    hf,hg,h.residual hw hs a,h.balance rfl hw,mul_comm (p.data z c w u a).normal]

theorem reverse (hs : Within σ T) (I) (w r : z.Paths) :
    a.flow c u T σ I w r = a.flow c u T σ.symm I (patch I r w) (patch I w r) := by
  by_cases h : a.flow c u T σ I w r = 0
  · by_cases hh : a.flow c u T σ.symm I (patch I r w) (patch I w r) = 0
    · exact h.trans hh.symm
    have he := a.reverse_nonzero c u hs.back hh
    have hp : patch I (patch I w r) (patch I r w) = w := by funext i;unfold patch;split <;> rfl
    have hq : patch I (patch I r w) (patch I w r) = r := by funext i;unfold patch;split <;> rfl
    rw [hp,hq,Equiv.symm_symm] at he
    exact he.symm
  exact a.reverse_nonzero c u hs h

end Brush.Ready

end Dilute
