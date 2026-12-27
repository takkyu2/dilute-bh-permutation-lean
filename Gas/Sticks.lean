module

public import Gas.Draws
public import Gas.Masses

/-!
# Finite stick breaking and its stability in ℓ¹
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

def laterDraws (u : Draws) : Draws := fun i => u (i+1)

def sticks : ℕ → ℝ → Draws → Pieces :=
  Nat.rec (motive := fun _ => ℝ → Draws → Pieces) (fun _ _ => 0)
    (fun _ next x u => (x*(u 0:ℝ)) ::ₘ next (x*(1-(u 0:ℝ))) (laterDraws u))

theorem sticks_zero (x : ℝ) (u : Draws) : sticks 0 x u = 0 := rfl

theorem sticks_succ (k : ℕ) (x : ℝ) (u : Draws) :
    sticks (k+1) x u = (x*(u 0:ℝ)) ::ₘ sticks k (x*(1-(u 0:ℝ))) (laterDraws u) := rfl

variable {x y : ℝ} {M : Pieces}

theorem remainder_nonneg (u : I) : 0 ≤ 1 - (u:ℝ) := sub_nonneg.mpr u.property.2

theorem valid_sticks (k : ℕ) (hx : 0 ≤ x) (u : Draws) : Valid (sticks k x u) := by
  induction k generalizing x u with
  | zero => exact valid_zero
  | succ k ih =>
    exact (ih (mul_nonneg hx (remainder_nonneg _)) (laterDraws u)).cons
      (mul_nonneg hx (u 0).property.1)

theorem sticks_mono (x : ℝ) (u : Draws) : Monotone (fun k => sticks k x u) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x u with
  | zero => simp [sticks_zero]
  | succ k ih =>
    exact Multiset.cons_le_cons _ (ih _ _)

theorem sticks_amount (k : ℕ) (hx : 0 ≤ x) (u : Draws) : (sticks k x u).sum ≤ x := by
  induction k generalizing x u with
  | zero => simpa [sticks_zero]
  | succ k ih =>
    rw [sticks_succ,Multiset.sum_cons]
    linarith only [ih (mul_nonneg hx (remainder_nonneg (u 0))) (laterDraws u)]

theorem sticks_grow (k : ℕ) (h : x ≤ y) (u : Draws) :
    (sticks k y u).sum - (sticks k x u).sum ≤ y-x := by
  induction k generalizing x y u with
  | zero => simpa [sticks_zero]
  | succ k ih =>
    simp only [sticks_succ,Multiset.sum_cons]
    linarith only [ih (mul_le_mul_of_nonneg_right h (remainder_nonneg (u 0))) (laterDraws u)]

theorem sticks_count (k : ℕ) (h : x ≤ y) (u : Draws) (t : ℝ) :
    ((sticks k x u).filter (t < ·)).card ≤ ((sticks k y u).filter (t < ·)).card := by
  induction k generalizing x y u with
  | zero => simp [sticks_zero]
  | succ k ih =>
    exact larger_cons (mul_le_mul_of_nonneg_right h (u 0).property.1)
      (ih (mul_le_mul_of_nonneg_right h (remainder_nonneg (u 0))) (laterDraws u))

theorem dist_sticks_le (k : ℕ) (hm : Valid M) (hy : 0 ≤ y) (h : x ≤ y) (u : Draws) :
    dist (sortMass (M + sticks k x u)) (sortMass (M + sticks k y u)) ≤ y-x := by
  rw [dist_comm,dist_ranked_of_le,Multiset.sum_add,Multiset.sum_add]
  · linarith only [sticks_grow k h u]
  exact ranked_order (hm.add (valid_sticks k hy u)) (fun t _ => by
    simp only [Multiset.filter_add, Multiset.card_add]
    exact Nat.add_le_add_left (sticks_count k h u t) _)

theorem dist_sticks (k : ℕ) (hm : Valid M) (hx : 0 ≤ x) (hy : 0 ≤ y) (u : Draws) :
    dist (sortMass (M + sticks k x u)) (sortMass (M + sticks k y u)) ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_sticks_le k hm hy h u
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact dist_sticks_le k hm hx h u

theorem sticks_cont {α : Type} [TopologicalSpace α] {a : α → ℝ} {v : α → Draws}
    (k : ℕ) (hm : Valid M) (ha : Continuous a) (hn : ∀ s, 0 ≤ a s) (hv : Continuous v) :
    Continuous (fun s => sortMass (M + sticks k (a s) (v s))) := by
  induction k generalizing M a v with
  | zero => simp [sticks_zero,continuous_const]
  | succ k ih =>
    let p := fun s => a s * (v s 0:ℝ)
    let b := fun s => a s * (1-(v s 0:ℝ))
    have hp (s) : 0 ≤ p s := mul_nonneg (hn s) (v s 0).property.1
    have hb (s) : 0 ≤ b s := mul_nonneg (hn s) (remainder_nonneg _)
    have hc : Continuous p := by unfold p; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro z
    have hi := ih (hm.cons (hp z)) (by unfold b;fun_prop) hb
      (show Continuous (fun s => laterDraws (v s)) by unfold laterDraws;fun_prop)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz := (tendsto_iff_dist_tendsto_zero.mp (hi.tendsto z))
    have ht := (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto z)).add hz
    rw [zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg)
    intro s
    simp only [sticks_succ,Multiset.add_cons,Multiset.cons_add]
    refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
    rw [Real.dist_eq]
    exact ((hm.add (valid_sticks k (hb s) _)).dist_cons (hp s) (hp z)).le

end Dilute
