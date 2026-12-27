module

public import Gas.CellLine
public import Gas.Channels
public import Gas.Abundance

/-!
# A staggered pair of cubic partitions with guaranteed overlap balls
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ}

structure Cells (L : ℕ) where
  n : ℕ
  x : Site L → Site n
  y : Site L → Site n
  cen : Site n → Site L

def extent (D : ℝ) := 8 * (coreRadius D + 2)

structure Cells.Fits (p : Cells L) (D h : ℝ) : Prop where
  count : side p.n * h ≤ side L
  first : ∀ u, separation (p.cen (p.x u)) u ≤ extent D * h
  second : ∀ u, separation (p.cen (p.y u)) u ≤ extent D * h
  covers : ∀ i j, Route.link i j → ∃ c, ∀ u, separation c u ≤ coreRadius D*h →
    p.x u = i ∧ p.y u = j

theorem extent_min {D : ℝ} (hd : 0 < D) : 1 ≤ extent D := by
  have hp : 0 ≤ coreRadius D := by unfold coreRadius;positivity
  unfold extent; linarith

namespace Ruler
variable (g : Ruler L n)
def cells : Cells L where
  n := n
  x u a := g.label 0 (u a)
  y u a := g.label 1 (u a)
  cen i a := g.start (i a)

theorem near_cell (b : ℕ) (hb : b ≤ 1) (u : Site L) :
    separation (fun a => g.start (g.label b (u a))) u ≤ 8*(g.w:ℝ) := by
  have he : shell ((fun a => g.start (g.label b (u a)))-u) ≤ 8*g.w :=
    Finset.sup_le fun a _ => g.near_start b hb (u a)
  unfold separation
  exact_mod_cast he

theorem fits {D h : ℝ} (hc : coreRadius D*h < g.w) (hl : h ≤ g.w)
    (hu : (g.w:ℝ) ≤ (coreRadius D + 2)*h) : g.cells.Fits D h := by
  have h1 : side n * (4*(g.w:ℝ)) ≤ side L := by
    unfold side;exact_mod_cast g.lower
  have h2 : side n * h ≤ side L := (mul_le_mul_of_nonneg_left
    (by linarith [Nat.cast_nonneg (α:=ℝ) g.w] : h ≤ 4*(g.w:ℝ)) (side_pos _).le).trans h1
  have h3 : 8*(g.w:ℝ) ≤ extent D * h := by unfold extent;linarith only [hu]
  refine ⟨h2,fun u => (g.near_cell 0 zero_le_one u).trans h3,
    fun u => (g.near_cell 1 le_rfl u).trans h3,?_⟩
  intro i j hij
  have hd (a : Axis) : j a = i a ∨ j a = i a + 1 := by
    rcases hij with rfl|⟨b,rfl⟩
    · exact Or.inl rfl
    by_cases he : a = b
    · right; simp [step,he]
    left; simp [step,he]
  let c : Site L := fun a => ↑(g.seed (i a) (j a))
  refine ⟨c,?_⟩
  intro u ha
  have hh (a : Axis) := g.shared (i a) (j a) (hd a) (u a)
    (lt_of_le_of_lt (in_shell (c-u) a) (Nat.cast_lt.mp (ha.trans_lt hc)))
  exact ⟨funext fun a => (hh a).1,funext fun a => (hh a).2⟩
end Ruler

end Dilute
