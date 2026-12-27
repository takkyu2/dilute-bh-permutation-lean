module

public import Gas.Positions
public import Gas.Exchange

/-!
# Diffusive exchange with explicit finite-mesh charges
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {n : ℕ} {g t : ℝ}

def bill (S : Segment L (DoubleFilm L n)) (g t : ℝ) (i : Fin N) (w : Family (DoubleFilm L n) N) :=
  ∑ k, charge g t (S.src (w i)) (S.dst (w i)) (w k)

theorem charge_swap (g t : ℝ) (x y z w : Site L) (u : DoubleFilm L n) :
    charge g t x z u + charge g t w y u = charge g t x y u + charge g t w z u := by
  unfold charge
  ring

theorem Half.swap (a : Half L n t) (hg : 0 ≤ g) (r : ℝ) (X Y : Config L N)
    {i j : Fin N} (ne : i ≠ j) :
    let S := two L hg a.pos.le n
    (1 + r - 0.02 - 2.02*g) * S.matrix N X Y ≤
      Real.exp r * min (S.matrix N X Y) (S.matrix N X (Y ∘ Equiv.swap i j)) +
      S.measure N (bill S g t i + bill S g t j) X Y := by
  let S := two L hg a.pos.le n
  have hn (i : Fin N) (w : Family (DoubleFilm L n) N) : 0 ≤ bill S g t i w :=
    sum_nonneg fun _ _ => charge_nn hg a.pos.le _ _ _
  refine (a.bridge hg).exchange X Y ne _ (by positivity) (by norm_num)
    (fun w => add_nonneg (hn i w) (hn j w)) (a.weight hg X Y ne) ?_ r
  intro w hx hy
  refine (replaced_cost S (two_symm _ _ _ _) _ _ w i j
    (fun k => charge g t (X i) (Y j) (w k))
    (fun k => charge g t (X j) (Y i) (w k)) (2.02*g)
    (fun k => a.charge_le hg _ _ _) (fun k => a.charge_le hg _ _ _)
    (fun u => (a.charge_le hg _ _ u).trans (a.charge_cap hg _ _ u))).trans_eq ?_
  rw [hx,hy,add_assoc _ (∑ _, _),add_comm _ (2.02*g)]
  simp only [bill,S,Segment.start,Segment.finish,Function.comp_apply,← sum_add_distrib]
  have e (k : Fin N) := charge_swap g t (S.src (w i)) (S.dst (w i)) (S.dst (w j))
    (S.src (w j)) (w k)
  simp only [S] at e
  rw [add_assoc,add_left_comm _ (2.02*g),← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun k _ => e k

end Dilute
