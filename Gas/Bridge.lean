module

public import Gas.Green

/-!
# Exact independent bridges between two cuts
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {Ω : Type} [Fintype Ω] {n : ℕ} {g t : ℝ}

structure Bridge (S : Segment L Ω) where
  pos : ∀ x y, 0 < S.single (fun _ => 1) x y

namespace Bridge

variable {S : Segment L Ω} (b : Bridge S)

def free (x y : Site L) : Law Ω where
  pm w := S.trialPath (fun _ => 1) x y w / S.single (fun _ => 1) x y
  nn w := by
    apply div_nonneg _ (b.pos x y).le
    rw [Segment.trialPath];split
    · exact mul_nonneg zero_le_one (S.nonneg _)
    exact le_rfl
  mass := by
    rw [← sum_div]
    exact div_self (b.pos _ _).ne'

theorem free_avg (x y : Site L) (f : Ω → ℝ) :
    (b.free x y).avg f = S.single f x y / S.single (fun _ => 1) x y := by
  simp only [Law.avg,free, ← mul_div_assoc,← sum_div]
  congr 1
  rw [Segment.single,of_apply]
  exact sum_congr rfl fun _ _ => by simp [Segment.trialPath,mul_ite]

theorem ends {x y : Site L} {w : Ω} (h : 0 < (b.free x y).pm w) :
    x = S.src w ∧ y = S.dst w := by
  by_contra hn
  simp [free,Segment.trialPath,hn] at h

def product (X Y : Config L N) := Law.pi (fun i => b.free (X i) (Y i))

def bareWeight (S : Segment L Ω) (X Y : Config L N) :=
  ∏ i, S.single (fun _ => 1) (X i) (Y i)

theorem measure (X Y : Config L N) (f : Family Ω N → ℝ) :
    S.measure N f X Y = bareWeight S X Y * (b.product X Y).avg
      (fun w => f w * Real.exp (-pairSum S.cost w)) := by
  simp only [Segment.measure_apply,bareWeight,product, Law.avg,Law.pi, free, prod_div_distrib,
    mul_sum]
  have hp : 0 < bareWeight S X Y := prod_pos fun _ _ => b.pos _ _
  refine sum_congr rfl fun w _ => ?_
  have he : (∏ i, S.trialPath (fun _ => 1) (X i) (Y i) (w i)) =
      if X = S.start w ∧ Y = S.finish w then ∏ i, S.w (w i) else 0 := by
    simp only [Segment.trialPath, one_mul, prod_ite_zero, mem_univ, forall_const,
      forall_and, ← funext_iff,Segment.start,Segment.finish,Function.comp_def]
    congr 1
  rw [he, Segment.fixed]
  unfold bareWeight at hp
  by_cases h : X = S.start w ∧ Y = S.finish w
  · simp only [ite_eq_left h, Segment.value]
    field_simp
  · simp [h]

theorem matrix (X Y : Config L N) :
    S.matrix N X Y = bareWeight S X Y * (b.product X Y).avg
      (fun w => Real.exp (-pairSum S.cost w)) := by
  simpa only [Segment.measure_base,one_mul] using b.measure X Y (fun _ => 1)

theorem endpoints {X Y : Config L N} {w : Family Ω N}
    (hw : 0 < (b.product X Y).pm w) : X = S.start w ∧ Y = S.finish w := by
  have h (i : Fin N) : 0 < (b.free (X i) (Y i)).pm (w i) := by
    apply lt_of_le_of_ne ((b.free _ _).nn _)
    intro he
    apply hw.ne'
    exact prod_eq_zero (mem_univ i) he.symm
  exact ⟨funext fun i => (b.ends (h i)).1, funext fun i => (b.ends (h i)).2⟩

end Bridge

end Dilute
