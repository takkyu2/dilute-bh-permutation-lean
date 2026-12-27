module

public import Gas.Floor

/-!
# Clipped change of measure for a transposition
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


def R (H : ℝ) := 1 + H^2 / floorWeight H
theorem R_one (h : 0 < H) : 1 ≤ R H :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (floor_pos h).le)

def ratioAt (I : Finset (Fin N)) (w : Family Ω N) :=
  a.panel s X (Y ∘ s.flip) I w / max (floorWeight H) (a.panel s X Y I w)

def acceptanceAt (w : Family Ω N) :=
  a.panel s X Y univ w / max (floorWeight H) (a.panel s X Y univ w)

def ratio (I : Finset (Fin N)) := observed S (fun U V => a.ratioAt s U V I)
def accept := observed S (fun U V => a.acceptanceAt s U (V ∘ s.flip))
def score (I : Finset (Fin N)) (w : Family Ω N) := 1 - a.ratio s I w

theorem den (I : Finset (Fin N)) (w : Family Ω N) :
    0 < max (floorWeight H) (a.panel s X Y I w) :=
  (floor_pos a.hp).trans_le (le_max_left _ _)

theorem rat_nonneg (I : Finset (Fin N)) (w : Family Ω N) : 0 ≤ a.ratioAt s X Y I w :=
  div_nonneg (a.panel_nn _ _ _ _ _) (a.den _ _ _ _ _).le

theorem rat_bound (I : Finset (Fin N)) (w : Family Ω N) : a.ratioAt s X Y I w ≤ R H := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact div_le_div₀ (sq_nonneg H) (a.panel_hi _ _ _ _ _) (floor_pos a.hp) (le_max_left _ _)

theorem score_bound (I : Finset (Fin N)) (w : Family Ω N) : |a.score s I w| ≤ R H := by
  have h1 : 0 ≤ a.ratio s I w := a.rat_nonneg _ _ _ _ _
  have h2 : a.ratio s I w ≤ R H := a.rat_bound _ _ _ _ _
  rw [score,abs_le]
  constructor <;> linarith [R_one a.hp]

theorem reject (w : Family Ω N) : 0 ≤ 1 - a.accept s w ∧ 1 - a.accept s w ≤ a.excess w := by
  let X := S.start w
  let Y := S.finish w ∘ s.flip
  change 0 ≤ 1 - a.acceptanceAt s X Y w ∧ 1 - a.acceptanceAt s X Y w ≤ _
  have h := a.den s X Y univ w
  unfold acceptanceAt
  refine ⟨sub_nonneg.mpr ((div_le_one h).mpr (le_max_right _ _)),?_⟩
  by_cases hw : a.excess w ≤ 1
  · have hl := a.panel_lo s X Y w hw
    rw [max_eq_right hl,div_self ((floor_pos a.hp).trans_le hl).ne',sub_self]
    exact a.nn w
  exact (sub_le_self _ (div_nonneg (a.panel_nn _ _ _ _ _) h.le)).trans (le_of_not_ge hw)

theorem avoid_score (q : Switch N) (h : s.avoids q) : s.external (a.score q s.out) := by
  intro w w' hw
  have hx (k : Fin N) (hk : k ∈ s.out) : S.start w k = S.start w' k := by
    simp [Segment.start,hw k hk]
  have hy (k : Fin N) (hk : k ∈ s.out) : S.finish w k = S.finish w' k := by
    simp [Segment.finish,hw k hk]
  have hb : ∀ k ∈ q.out ∩ s.out, w k = w' k := fun k hk => hw k (mem_inter.mp hk).2
  simp only [score,ratio,observed,ratioAt]
  rw [a.panel_agree q _ (S.finish w ∘ q.flip) _ (hx _ h.1) (hx _ h.2)
      (Y' := S.finish w' ∘ q.flip) (by simp [hy _ h.2]) (by simp [hy _ h.1]) hb,
    a.panel_agree q _ _ _ (hx _ h.1) (hx _ h.2) (hy _ h.1) (hy _ h.2) hb]

theorem move (f : Family Ω N → ℝ) (hf : s.external f) :
    S.measure N (fun w => a.ratio s univ w * f w) X Y =
      S.measure N (fun w => a.accept s w * f w) X (Y ∘ s.flip) := by
  have hr : s.external (fun w => a.ratioAt s X Y univ w * f w) := by
    intro w w' hw
    have h : ∀ k ∈ s.out ∩ univ, w k = w' k := fun k hk => hw k (mem_inter.mp hk).1
    dsimp only
    rw [hf _ _ hw,ratioAt,ratioAt,a.panel_agree s X Y _ rfl rfl rfl rfl h,
      a.panel_agree s X (Y ∘ s.flip) _ rfl rfl rfl rfl h]
  have hq : s.external (fun w => a.acceptanceAt s X Y w * f w) := by
    intro w w' hw
    have h : ∀ k ∈ s.out ∩ univ, w k = w' k := fun k hk => hw k (mem_inter.mp hk).1
    dsimp only
    rw [hf _ _ hw,acceptanceAt,acceptanceAt,
      a.panel_agree s X Y _ rfl rfl rfl rfl h]
  erw [observe (S := S) X Y (fun U V w => a.ratioAt s U V univ w * f w),
    observe (S := S) X (Y ∘ s.flip) (fun U V w => a.acceptanceAt s U (V ∘ s.flip) w * f w),
    show (Y ∘ s.flip) ∘ s.flip = Y by ext; simp,
    a.integrate s X Y (fun _ _ => rfl) _ hr,
    a.integrate s X Y (Y' := Y ∘ s.flip) (fun i hi => by simp [s.fixed hi]) _ hq]
  congr 1
  apply Law.congr
  intro w _
  unfold ratioAt acceptanceAt
  ring

end Control

end Dilute
