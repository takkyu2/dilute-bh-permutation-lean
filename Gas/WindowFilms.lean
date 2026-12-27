module

public import Gas.MarkedCut

/-!
# Uniform bounds for all marked slots at a sufficiently fine mesh
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def markBudget (L N : ℕ) (g β D s R : ℝ) := order N * (sectorZ L N g β*softBudget L N D s R)
def allowance (L N : ℕ) (g D s R r : ℝ) := s/R*Real.exp (-(r*(D^14*(g*rho L N))))

theorem markBudget_pos (L N : ℕ) (g β D s R : ℝ) : 0 < markBudget L N g β D s R :=
  mul_pos (order_pos _) (mul_pos (sector_pos _ _ _ _) (by unfold softBudget;positivity))

theorem circle_limit {A : ℕ → Raw L N} {B : Raw L N} (h : MatLimit A B) :
    Tendsto (fun n => circle (A n)) atTop (𝓝 (circle B)) := by
  simp only [circle_eq]
  exact (h.stamp.tr).const_mul _

structure WindowFilms (L N : ℕ) (g β r : ℝ) (Ω : ℕ → Type) [∀ n, Fintype (Ω n)]
    (S : ∀ n, Segment L (Ω n)) (U : ℕ → Raw L N) : Prop where
  nonneg : ∀ n X Y, 0 ≤ U n X Y
  inside : ∀ j, MatLimit (fun n => (S n).matrix j) (paths L j g r)
  outside : MatLimit U (paths L N g (β-r))
  left : 0 ≤ r
  right : 2*r ≤ β

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {S : ∀ n, Segment L (Ω n)}
  {U : ℕ → Raw L N} {g β h D s R r : ℝ} {p : Landscape L}

namespace Bulk
variable (a : Bulk L N g β h D) (win : WindowFilms L N g β r Ω S U)
include a win

theorem within_slots (e : Slots N k) (hp : Soft (g*rho L N) p) (hs : 0 < s)
    (hs' : 2*s ≤ 1/D^2) (hr : (∑ x, p x) ≤ R) (hr0 : 0 < R) :
    ∀ᶠ n in atTop, ∀ (f : Ω n → ℝ), (∀ i, 0 ≤ f i) →
      (∀ x y, (S n).single f x y ≤ allowance L N g D s R r * p x * p y) →
      (N.choose k : ℝ)*cut (S n) (U n) (fun w => ∏ i, f (markedPart e w i)) ≤
        3*markBudget L N g β D s R := by
  let A := takeTags e p
  let c := allowance L N g D s R r
  let z := (N.choose k : ℝ)
  have he := (circle_limit ((((MatLimit.const Aᵀ).mul (win.inside (N-k))).mul
    (MatLimit.const A)).mul win.outside)).const_mul (z*c^k)
  have hm : z*c^k * circle (Aᵀ * paths L (N-k) g r * A * paths L N g (β-r)) <
      3*markBudget L N g β D s R := by
    rw [circle_slab,stamped_take]
    have h1 : c^k = (s/R)^k * Real.exp (-(r*(k*(D^14*(g*rho L N))))) := by
      unfold c allowance
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2
      ring
    have h2 := mul_le_mul_of_nonneg_left (a.compress_soft e hp hs hs' hr hr0 win.left win.right)
      (order_pos N).le
    apply lt_of_le_of_lt _ (show 2*markBudget L N g β D s R < 3*markBudget L N g β D s R from
      mul_lt_mul_of_pos_right (by norm_num) (markBudget_pos _ _ _ _ _ _ _))
    rw [h1]
    unfold z markBudget
    linarith only [h2]
  filter_upwards [he.eventually (gt_mem_nhds hm)] with n hn
  intro f hf hp'
  exact (mul_le_mul_of_nonneg_left (marked_cut e (S n) (U n) (win.nonneg n) hf hp')
    (Nat.cast_nonneg _)).trans (by rw [← mul_assoc];exact hn.le)

theorem within_subset (I : Finset (Fin N)) (hp : Soft (g*rho L N) p) (hs : 0 < s)
    (hs' : 2*s ≤ 1/D^2) (hr : (∑ x, p x) ≤ R) (hr0 : 0 < R) :
    ∀ᶠ n in atTop, ∀ (f : Ω n → ℝ), (∀ i, 0 ≤ f i) →
      (∀ x y, (S n).single f x y ≤ allowance L N g D s R r * p x * p y) →
      (N.choose I.card : ℝ)*cut (S n) (U n) (fun w => ∏ i ∈ I, f (w i)) ≤
        3*markBudget L N g β D s R := by
  obtain ⟨e,he⟩ := slots_subset (I:=I) rfl
  filter_upwards [a.within_slots win e hp hs hs' hr hr0] with n hn
  simpa only [he,markedPart,Function.comp_apply] using hn

end Bulk

end Dilute
