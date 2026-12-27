module

public import BH.PathTrace

/-!
# Resampling a pair and keeping the old environment
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {Ω : Type} {i j : Fin N}

theorem amount_add (S : Segment L Ω) (sym : ∀ a b, S.cost a b = S.cost b a)
    (w : Family Ω N) (i : Fin N) (z : Ω) :
    pairSum S.cost (Function.update w i z) ≤ pairSum S.cost w + ∑ k, S.cost z (w k) := by
  have aux (k l : Fin N) :
      (if k = l then 0 else S.cost (Function.update w i z k) (Function.update w i z l)) ≤
      (if k = l then 0 else S.cost (w k) (w l)) +
        (if k = i then S.cost z (w l) else 0) + (if l = i then S.cost z (w k) else 0) := by
    by_cases hk : k = i
    · subst k
      by_cases hl : l = i
      · subst l; simp; exact S.repels _ _
      simp [hl,Ne.symm hl,S.repels]
    by_cases hl : l = i
    · subst l; simp [hk,sym (w k) z,S.repels]
    simp [hk,hl]
  have h := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun l _ => aux k l
  simp only [sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ, ite_true] at h
  unfold pairSum
  linarith

theorem amount_two (S : Segment L Ω) (sym : ∀ a b, S.cost a b = S.cost b a)
    (w : Family Ω N) (i j : Fin N) (u v : Ω) :
    pairSum S.cost (Function.update (Function.update w i u) j v) ≤
      pairSum S.cost w + (∑ k, S.cost u (w k)) + (∑ k, S.cost v (w k)) + S.cost v u := by
  refine (amount_add S sym _ j v).trans ?_
  rw [add_assoc _ (∑ k, S.cost v (w k))]
  apply add_le_add (amount_add S sym w i u)
  rw [← show (∑ k : Fin N, if k = i then S.cost v u else 0) = S.cost v u by simp,
    ← sum_add_distrib]
  exact sum_le_sum fun k _ => by
    by_cases h : k = i <;> simp [h,S.repels]

variable [Fintype Ω]

theorem replace_two (p q : Fin N → Law Ω) (ne : i ≠ j)
    (agree : ∀ k, k ≠ i → k ≠ j → p k = q k) (f : Family Ω N → ℝ) :
    (Law.pi q).avg f = (Law.pi p).avg fun w => (q i).avg fun u =>
      (q j).avg fun v => f (Function.update (Function.update w i u) j v) := by
  have one (p : Fin N → Law Ω) (i : Fin N) (r : Law Ω) (f : Family Ω N → ℝ) :
      (Law.pi (Function.update p i r)).avg f =
        (Law.pi p).avg fun w => r.avg fun u => f (Function.update w i u) := by
    let a := Function.update p i r
    have ha : patch {i} a p = a := by
      funext k
      by_cases h : k = i <;> simp [patch,h,a]
    have e := Law.pi_patch a p {i} f
    rw [ha, Law.swap] at e
    refine e.trans ?_
    apply Law.congr
    intro w _
    have hh (z : Fin N → Ω) : patch {i} z w = Function.update w i (z i) := by
      funext k
      by_cases h : k = i <;> simp [patch,h]
    simp_rw [hh]
    simpa [a] using Law.pi_one a i (fun u => f (Function.update w i u))
  have h : Function.update (Function.update p i (q i)) j (q j) = q := by
    funext k
    by_cases hk : k = i
    · subst k; simp [ne]
    by_cases hl : k = j
    · subst k; simp
    simp [hk,hl,agree k hk hl]
  conv_lhs => rw [← h]
  rw [one,one]

theorem replaced_cost (S : Segment L Ω) (sym : ∀ a b, S.cost a b = S.cost b a)
    (p q : Law Ω) (w : Family Ω N) (i j : Fin N) (a b : Fin N → ℝ) (m : ℝ)
    (hp : ∀ k, p.avg (fun u => S.cost u (w k)) ≤ a k)
    (hq : ∀ k, q.avg (fun v => S.cost v (w k)) ≤ b k)
    (hm : ∀ u, q.avg (fun v => S.cost v u) ≤ m) :
    (p.avg fun u => q.avg fun v =>
      pairSum S.cost (Function.update (Function.update w i u) j v)) ≤
      pairSum S.cost w + (∑ k, a k) + (∑ k, b k) + m := by
  refine (p.mono (fun u => q.mono (amount_two S sym w i j u))).trans ?_
  simp only [Law.add,Law.const,Law.sum]
  exact add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun k _ => hp k))
    (sum_le_sum fun k _ => hq k)) ((p.mono hm).trans_eq (p.const m))

theorem tangent (p : Law Ω) (z : Ω → ℝ) {u k : ℝ} :
    (1 + k + u - p.avg z) * Real.exp (-u) ≤
      Real.exp k * (p.avg fun w => Real.exp (-z w)) := by
  have h := p.mono (f := fun w => (1 + k + u - z w) * Real.exp (-u))
    (k := fun w => Real.exp k * Real.exp (-z w)) fun w => by
      rw [← Real.exp_add,show k + -z w = (k + u - z w) + -u by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (k + u - z w)]
  simpa only [Law.mul,Law.sub,Law.const,Law.smul] using h


theorem tangent_two (p q : Law Ω) (z : Ω → Ω → ℝ) {u k c : ℝ}
    (h : (p.avg fun a => q.avg (z a)) ≤ u + c) :
    (1 + k - c) * Real.exp (-u) ≤
      Real.exp k * (p.avg fun a => q.avg fun b => Real.exp (-z a b)) := by
  refine le_trans (b := (1+k+u-(p.avg fun a => q.avg (z a))) * Real.exp (-u))
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) ?_
  refine (tangent p _).trans (mul_le_mul_of_nonneg_left (p.mono ?_) (Real.exp_pos _).le)
  intro a
  have H := q.jensen (fun b => -z a b)
  simpa [Law.avg] using H

end Dilute
