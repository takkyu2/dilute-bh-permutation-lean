module

public import Gas.Class
public import Gas.Quadratic

/-!
# Parity classes of aligned switches and two-sided comparison
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {π σ : Perm N} {J : Fin k → Switch N}

theorem Matching.commute (h : Matching J) (i j : Fin k) : Commute (J i).flip (J j).flip := by
  by_cases e : i = j
  · subst j; exact Commute.refl _
  have he := h i j e
  change (J i).flip * Equiv.swap (J j).i (J j).j = _
  rw [Equiv.mul_swap_eq_swap_mul,(J i).fixed he.1,(J i).fixed he.2]
  rfl

structure Aligned (π : Perm N) (J : Fin k → Switch N) : Prop where
  matchers : Matching J
  step : ∀ i j, j.val = i.val+1 → π * (J i).flip = (J j).flip * π

namespace Aligned
variable (a : Aligned π J)
include a

theorem turn (i : Fin k) : Aligned (π*(J i).flip) J where
  matchers := a.matchers
  step j l h := by
    rw [mul_assoc,(a.matchers.commute i j).eq,← mul_assoc,a.step j l h,mul_assoc]

theorem same (i j : Fin k) : IsConj (π*(J i).flip) (π*(J j).flip) := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have hh (l : Fin (k+1)) : IsConj (π*(J 0).flip) (π*(J l).flip) := by
      induction l using Fin.induction with
      | zero => exact .refl _
      | succ l ih =>
        refine ih.trans (isConj_iff.mpr ⟨(J l.succ).flip,?_⟩)
        rw [a.step l.castSucc l.succ rfl,← mul_assoc,Switch.twice,one_mul,Switch.inv]
    exact (hh i).symm.trans (hh j)

theorem even (i j : Fin k) : IsConj (π*(J i).flip*(J j).flip) π := by
  have h := (a.turn i).same j i
  rwa [mul_assoc π (J i).flip (J i).flip,Switch.twice,mul_one] at h

end Aligned

def Slope (p b : Perm N → ℝ) (A : ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃π : Perm N⦄ ⦃J : Fin k → Switch N⦄, Aligned π J → ∀ i,
    k * |p (π*(J i).flip) - p π| ≤ A * (p π + p (π*(J i).flip)) +
      k * A * (b π + b (π*(J i).flip))

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ} {D : Raw L N}
namespace Control

variable (a : Control S N H) (d : Tail D)
    (hb : Central (fun π => pinned S D π a.excess))
include d hb

theorem oriented (ha : Aligned π J) (i : Fin k) :
    k * (twisted (S.matrix N * D) (π*(J i).flip) - twisted (S.matrix N * D) π) ≤
      value H * (twisted (S.matrix N * D) π + twisted (S.matrix N * D) (π*(J i).flip)) +
      k * value H * (pinned S D π a.excess + pinned S D (π*(J i).flip) a.excess) := by
  have hp := ((matrix_relabel S).mul d.relabel).central
  exact a.slope d π _ (Nat.zero_lt_of_lt i.isLt) ha.matchers
    (fun j => hp (ha.same j i)) (fun j => hb (ha.same j i)) (fun j l => hp (ha.even j l))

theorem both :
    Slope (twisted (S.matrix N * D)) (fun π => pinned S D π a.excess) (value H) := by
  intro k π J ha i
  have hf := a.oriented d hb ha i
  have hr := a.oriented d hb (ha.turn i) i
  rw [mul_assoc π, Switch.twice,mul_one] at hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),abs_le]
  dsimp only
  exact ⟨by linarith only [hr],hf⟩

end Control

end Dilute
