module

public import Gas.Bridge

/-!
# Two halves of a diffusive interval
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {n : ℕ} {g t : ℝ}

abbrev DoubleFilm (L n : ℕ) := Film L n × Film L n

def two (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :=
  (slice L hg ht n).link (slice L hg ht n)

theorem two_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (two L hg ht n).matrix N = micro L N g t ^ (n+n) := by
  rw [two,Segment.link_matrix,slice_matrix,pow_add]

theorem two_symm (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (a b : DoubleFilm L n) :
    (two L hg ht n).cost a b = (two L hg ht n).cost b a := by
  simp only [two,Segment.link,fee_sum]
  have h (x y : Site L) : sameSite x y = sameSite y x := by simp [sameSite,eq_comm]
  congr 1 <;> exact sum_congr rfl fun _ _ => congrArg _ (h _ _)

namespace Half

variable (a : Half L n t) (hg : 0 ≤ g)

theorem one :
    (two L hg a.pos.le n).single (fun _ => 1) = walk L (side L ^ 2) := by
  rw [two, Segment.link_single_free,slice_single, ← walk_add,a.span,add_halves]

theorem full (L : ℕ) : side L ^ 2 / 2 ≤ side L ^ 2 := by nlinarith [sq_nonneg (side L)]

theorem bridge : Bridge (two L hg a.pos.le n) where
  pos x y := by
    rw [a.one]
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (mix_half (full L) x y).1)
      (volume_pos L).le

theorem ratio (x y z : Site L) {s : ℝ} (hs : side L ^ 2 / 2 ≤ s) :
    walk L s x z ≤ 1.008 * walk L (side L^2) x y := by
  apply le_of_mul_le_mul_left _ (volume_pos L)
  linarith [(mix_half hs x z).2, (mix_half (full L) x y).1]

theorem weight (X Y : Config L N) {i j : Fin N} (h : i ≠ j) :
    Bridge.bareWeight (two L hg a.pos.le n) X Y ≤
      Real.exp 0.02 * Bridge.bareWeight (two L hg a.pos.le n) X (Y ∘ Equiv.swap i j) := by
  simp only [Bridge.bareWeight,a.one,Function.comp_apply]
  let I := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj,
    ← mul_prod_erase _ (fun k => walk L (side L ^ 2) (X k) (Y (Equiv.swap i j k))) (mem_univ i),
    ← mul_prod_erase _ _ hj,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have e : (∏ k ∈ I, walk L (side L^2) (X k) (Y (Equiv.swap i j k))) =
      ∏ k ∈ I, walk L (side L^2) (X k) (Y k) := by
    apply prod_congr rfl
    intro k hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [e]
  have hp : ∀ x y, 0 ≤ walk L (side L ^ 2) x y := walk_nonneg (sq_nonneg _)
  have hu := mul_le_mul (ratio (X i) (Y j) (Y i) (full L))
    (ratio (X j) (Y i) (Y j) (full L)) (hp _ _) (mul_nonneg (by norm_num) (hp _ _))
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hp _ _)
  linarith [mul_le_mul_of_nonneg_right (show (1.008:ℝ)*1.008 ≤ Real.exp 0.02 by
    linarith [Real.add_one_le_exp 0.02]) (mul_nonneg
        (hp (X i) (Y j)) (hp (X j) (Y i)))]

end Half

end Dilute
