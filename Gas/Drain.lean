module

public import Gas.Integrated

/-!
# Simultaneous row and column bounds for all bridge charges
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n m : ℕ} {D C g t : ℝ}

abbrev early (s : MomentPair n) := instant s
abbrev late (s : MomentPair n) := n - instant s
abbrev Readings (L N n : ℕ) := MomentPair n → Config L N

def drain (D C g t : ℝ) (m : ℕ) (l : MomentPair n → ℕ) (X : Readings L N n) :=
  t/2 * ∑ s, spill D C g (l s*t) m (X s)

def doubleDrain (D C g t : ℝ) (m : ℕ) (X Y : Readings L N n) :=
  bridgeFactor D * (drain D C g t m early X + drain D C g t m late Y)

def moving (w : Family (DoubleFilm L n) N) : Readings L N n :=
  fun s => seen L s (Prod.fst ∘ w)

def returning (w : Family (DoubleFilm L n) N) : Readings L N n :=
  fun s => seen L s (Prod.snd ∘ w)

def bad (D C g t : ℝ) (m : ℕ) (X Y : Config L N) (w : Family (DoubleFilm L n) N) :=
  doubleDrain D C g t m (moving w) (returning w) +
  doubleDrain D C g t m (n := n) (fun _ => X) (fun _ => Y)

def rowCap (D C : ℝ) (m : ℕ) := bridgeFactor D * (integratedCap D C m + integratedCap D C m)

theorem doubleDrain_nn (hd : 0 < D) (ht : 0 ≤ t) (C g : ℝ) (m : ℕ) (X Y : Readings L N n) :
    0 ≤ doubleDrain D C g t m X Y := by
  apply mul_nonneg (bridgeFactor_pos hd).le
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => spill_nn _ _ _ _ _ _))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => spill_nn _ _ _ _ _ _))

namespace Span

variable (a : Span L n t D) (hc : 0 ≤ C) (g : ℝ) (m : ℕ)
include a hc

theorem drain_bound (l : MomentPair n → ℕ) (hl : l = early ∨ l = late) (X : Readings L N n)
    (x : MomentPair n → Site L) :
    t/2 * (∑ s, cloud g (l s*t) (x s) (X s)) ≤ integratedCap D C m + drain D C g t m l X := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun s _ =>
    cloud_cap D C g (l s*t) m (x s) (X s)) (half_pos a.pos).le).trans ?_
  rw [sum_add_distrib,mul_add]
  apply add_le_add _ le_rfl
  rcases hl with rfl | rfl
  · exact a.integrated_threshold hc m
  rw [show (∑ s : MomentPair n, threshold L (late s*t) D C m) =
    ∑ s : MomentPair n, threshold L (early s*t) D C m from
      reflected_quadrature (fun i => threshold L (i*t) D C m)]
  exact a.integrated_threshold hc m

theorem both (X Y : Readings L N n) (x y : MomentPair n → Site L) :
    bridgeFactor D * (t/2 * (∑ s, cloud g (early s*t) (x s) (X s)) +
      t/2 * (∑ s, cloud g (late s*t) (y s) (Y s))) ≤
      rowCap D C m + doubleDrain D C g t m X Y := by
  rw [rowCap,doubleDrain,← mul_add (bridgeFactor D),add_add_add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (a.drain_bound hc g m early (.inl rfl) X x) (a.drain_bound hc g m late (.inr rfl) Y y))
    (bridgeFactor_pos a.dp).le

theorem row (X Y : Config L N) (w : Family (DoubleFilm L n) N) (x y : Site L) :
    (∑ i, levy D g t x y (w i)) ≤ rowCap D C m + bad D C g t m X Y w := by
  refine le_trans ?_ (add_le_add_right (le_add_of_nonneg_right
    (doubleDrain_nn a.dp a.pos.le _ _ _ _ _)) _)
  refine le_trans (le_of_eq ?_) (a.both hc g m (moving w) (returning w) (fun _ => x) (fun _ => y))
  simp only [levy,earlyCharge,lateCharge,cloud,← mul_sum,sum_add_distrib,moving,returning,
    seen,Function.comp_apply,early,late]
  rw [sum_comm (α := Fin N),sum_comm (α := Fin N)]
  ring

theorem column (X Y : Config L N) (w : Family (DoubleFilm L n) N) (u : DoubleFilm L n) :
    (∑ i, levy D g t (X i) (Y i) u) ≤ rowCap D C m + bad D C g t m X Y w := by
  refine le_trans ?_ (add_le_add_right (le_add_of_nonneg_left
    (doubleDrain_nn a.dp a.pos.le _ _ _ _ _)) _)
  refine le_trans (le_of_eq ?_) (a.both hc g m (fun _ => X) (fun _ => Y)
    (fun s => readAt L s u.1) (fun s => readAt L s u.2))
  simp only [levy,earlyCharge,lateCharge,cloud,← mul_sum,sum_add_distrib,early,late]
  rw [sum_comm (α := Fin N),sum_comm (α := Fin N)]
  simp only [walk_symm _ (X _) _,walk_symm _ (Y _) _]
  ring

end Span

end Dilute
