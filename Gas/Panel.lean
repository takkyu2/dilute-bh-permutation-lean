module

public import Gas.Control

/-!
# Conditional two-path weights and exact integration at fixed boundary data
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}

def Switch.external (s : Switch N) (f : Family Ω N → ℝ) : Prop :=
  ∀ w w', (∀ i ∈ s.out, w i = w' i) → f w = f w'

namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)

def unitWeight (S : Segment L Ω) (x y : Site L) := volume L * S.single (fun _ => 1) x y

def direct (S : Segment L Ω) (s : Switch N) (X Y : Config L N) :=
  unitWeight S (X s.i) (Y s.i) * unitWeight S (X s.j) (Y s.j)

def panel (I : Finset (Fin N)) (w : Family Ω N) :=
  direct S s X Y * ((a.free (X s.i) (Y s.i)).avg fun u =>
    (a.free (X s.j) (Y s.j)).avg fun v => Real.exp (-s.fee S.cost I w u v))

theorem panel_agree (I : Finset (Fin N)) {X' Y' : Config L N} {w w' : Family Ω N}
    (h1 : X s.i = X' s.i) (h2 : X s.j = X' s.j)
    (h3 : Y s.i = Y' s.i) (h4 : Y s.j = Y' s.j)
    (hw : ∀ k ∈ s.out ∩ I, w k = w' k) :
    a.panel s X Y I w = a.panel s X' Y' I w' := by
  have he (u v : Ω) : s.fee S.cost I w u v = s.fee S.cost I w' u v := by
    unfold Switch.fee
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => by rw [hw k hk])
  simp only [panel,direct,h1,h2,h3,h4,he]

def outsideWeight (S : Segment L Ω) (s : Switch N) (X Y : Config L N) :=
  (∏ i ∈ s.out, S.single (fun _ => 1) (X i) (Y i)) / volume L ^ 2

theorem split_weight {Y' : Config L N} (hy : ∀ k ∈ s.out, Y' k = Y k) :
    Bridge.bareWeight S X Y' = outsideWeight S s X Y * direct S s X Y' := by
  unfold Bridge.bareWeight outsideWeight direct unitWeight
  rw [s.split_prod,show (∏ i ∈ s.out, S.single (fun _ => 1) (X i) (Y' i)) =
    ∏ i ∈ s.out, S.single (fun _ => 1) (X i) (Y i) from prod_congr rfl fun i hi => by rw [hy i hi]]
  have := volume_pos L
  field_simp

theorem integrate {Y' : Config L N} (hy : ∀ k ∈ s.out, Y' k = Y k)
    (f : Family Ω N → ℝ) (hf : s.external f) :
    S.measure N f X Y' = outsideWeight S s X Y * ((a.product X Y).avg fun w =>
      a.panel s X Y' univ w * f w * Real.exp (-s.bathFee S.cost w)) := by
  rw [a.measure,split_weight s X Y hy]
  let p (T : Config L N) := fun i => a.free (X i) (T i)
  have ha (k : Fin N) (hi : k ≠ s.i) (hj : k ≠ s.j) : p Y k = p Y' k := by
    simp only [p,hy k (s.outside.mpr ⟨hi,hj⟩)]
  unfold Bridge.product
  rw [replace_two (p Y) (p Y') s.ne ha,mul_assoc,← Law.smul]
  congr 1
  apply Law.congr
  intro w _
  have hf' (u v : Ω) : f (s.set w u v) = f w :=
    hf _ _ fun _ hk => s.set_out _ _ _ hk
  simp only [p,show ∀ u v, Function.update (Function.update w s.i u) s.j v = s.set w u v
    from fun _ _ => rfl, hf',s.energy S.cost a.sym,neg_add,Real.exp_add,Law.smul,Law.mul,panel]
  ring

def observed (S : Segment L Ω) (F : Config L N → Config L N → Family Ω N → ℝ)
    (w : Family Ω N) := F (S.start w) (S.finish w) w

theorem observe (F : Config L N → Config L N → Family Ω N → ℝ) :
    S.measure N (observed S F) X Y = S.measure N (F X Y) X Y := by
  rw [Segment.measure_apply,Segment.measure_apply]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : X = S.start w ∧ Y = S.finish w
  · rw [h.1,h.2];rfl
  simp [Segment.fixed,h]

end Control

end Dilute
