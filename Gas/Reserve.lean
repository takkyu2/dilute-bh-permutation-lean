module

public import Gas.Useful
public import Gas.PaintCapacity

/-!
# Counting failures at a cell and usable common slots on both faces
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}

def available (p : Brush D) (z : Trial D) (c : z.Point → z.Point) (w : z.Paths) :=
  univ.filter (p.usable z c w)

theorem available_iff (p : Brush D) (z : Trial D) (c : z.Point → z.Point) (w : z.Paths) (i) :
    i ∈ p.available z c w ↔ p.usable z c w i := by simp [available]

theorem same_center {c c' : z.Point → z.Point} {w : z.Paths} {i}
    (he : c (z.S.start w i) = c' (z.S.start w i)) : p.usable z c w i ↔ p.usable z c' w i := by
  simp only [usable,aligned,he]

variable {w v : z.Paths}

theorem Ample.exceptions (a : p.Ample d ε z w) {q : Cells z.L} (x : z.Point → Site q.n)
    (hx : ∀ u, separation (q.cen (x u)) u ≤ extent D*z.h) (y : Site q.n)
    {I : Finset (Fin z.N)} (hI : ∀ i ∈ I, x (z.S.start w i) = y) :
    ((I \ p.available z (q.cen ∘ x) w).card:ℝ) ≤ ε*z.loadB := by
  apply le_trans _ (a.bad (q.cen y))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_sdiff.mp hi
  have h := hI i hi
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [← h];exact hx _⟩,?_⟩
  exact fun hh => he ((p.available_iff _ _ _ _).mpr
    ((same_center (p:=p) (z:=z) (w:=w) (i:=i) (c:=q.cen ∘ x) (c':=fun _ => q.cen y)
      (by simp [h])).mpr hh))

theorem Ample.bounds (a : p.Ample d ε z w) {q : Cells z.L} (x : z.Point → Site q.n)
    (hx : ∀ u, separation (q.cen (x u)) u ≤ extent D*z.h) (y : Site q.n) :
    ((Route.pool (x ∘ z.S.start w) univ y).card:ℝ) ≤ d*z.loadB := by
  apply le_trans _ (a.cap (q.cen y))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← ((Route.in_pool _ _).mp hi).2]
  exact hx _

theorem Ample.global_bound (a : p.Ample d ε z w) (hε : 0 ≤ ε) {q : Cells z.L} (h : q.Fits D z.h) :
    (((univ \ p.available z (q.cen ∘ q.y) w).card):ℝ) ≤ ε*z.N := by
  let X := z.S.start w
  let I := p.available z (q.cen ∘ q.y) w
  have he (y : Site q.n) :
      Route.pool (q.y ∘ X) (univ \ I) y = Route.pool (q.y ∘ X) univ y \ I := by
    ext i
    simp [Route.in_pool,Finset.mem_sdiff,and_comm]
  have hh := sum_le_sum (s:=univ) fun y _ => a.exceptions (q:=q) q.y h.second y
    (I:=Route.pool (q.y ∘ X) univ y) (fun _ hi => ((Route.in_pool _ _).mp hi).2)
  have hg := pool_sum (q.y ∘ X) (univ \ I) (fun _ => (1:ℝ))
  simp only [he,sum_const,nsmul_eq_mul,mul_one] at hg
  change ((univ \ I).card:ℝ) ≤ _
  rw [← hg]
  apply hh.trans
  rw [sum_const,nsmul_eq_mul,card_univ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.count_mass z.a.hp z.N) hε

theorem Ample.reserve (a : p.Ample d ε z w) (b : p.Ample d ε z v)
    (he : z.S.start w = z.S.start v) (hε : 4*ε ≤ coreRate D)
    {q : Cells z.L} (h : q.Fits D z.h) {x y : Site q.n} (hl : link x y) :
    let I := Painting.common (q.x ∘ z.S.start w) (q.y ∘ z.S.start w) x y
    let A := p.available z (q.cen ∘ q.x) w
    let B := p.available z (q.cen ∘ q.y) v
    coreRate D/2 * z.loadB ≤ ((I ∩ A ∩ B).card:ℝ) := by
  intro I A B
  obtain ⟨c,hc⟩ := h.covers x y hl
  have h1 : coreRate D*z.loadB ≤ (I.card:ℝ) := by
    apply (a.core c).trans
    exact Nat.cast_le.mpr (card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _,hc _ (mem_filter.mp hi).2⟩)
  have h2 : ((I \ A).card:ℝ) ≤ ε*z.loadB :=
    a.exceptions (q:=q) q.x h.first x fun _ hi => (mem_filter.mp hi).2.1
  have h3 : (((I ∩ A) \ B).card:ℝ) ≤ ε*z.loadB :=
    b.exceptions (q:=q) q.y h.second y fun _ hi => by
      rw [← he];exact (mem_filter.mp (mem_inter.mp hi).1).2.2
  have hf (X Y : Finset (Fin z.N)) :
      ((X \ Y).card:ℝ) + ((X ∩ Y).card:ℝ) = X.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_inter]
  linarith only [h1,h2,h3,hf I A,hf (I ∩ A) B,mul_le_mul_of_nonneg_right hε z.Jpos.le]

end Brush

end Dilute
