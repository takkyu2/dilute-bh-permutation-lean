module

public import Gas.Thick
public import Gas.RayLower

/-!
# Parameters of the local marking procedure
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
structure Brush (D : ℝ) where
  R : ℝ
  K : ℝ
  J : ℝ
  M : ℝ
  H : ℝ
  Q : ℝ
  hd : 0 < D
  hr : 1 ≤ R
  hk : 2 ≤ K
  hj : 0 < J
  hm : 0 < M
  hh : 0 < H
  motion : motionNeeded D (2*R) ≤ H
  hq : K ≤ Q
  row : wingPeak D*102400000000*H/Q ≤ rayFloor D (2*R) M/16

namespace Brush
variable (p : Brush D) {z : Trial D}

def budget := rayFloor D (2*p.R) p.M/16
def chance := (4*p.budget)/(4*p.budget + wingPeak D)
def degree := ⌈4000*p.J*(p.Q/p.K)⌉₊ + 1
def speed := yieldRate p.chance p.degree

theorem budget_pos : 0 < p.budget := div_pos (rayFloor_pos _ _ _) (by norm_num)
theorem chance_pos : 0 < p.chance := by
  have := p.budget_pos;have := wingPeak_pos p.hd
  unfold chance;positivity
theorem degree_pos : 0 < p.degree := Nat.succ_pos _
theorem yield_pos : 0 < p.speed := Marks.yield_pos p.chance_pos p.degree_pos

structure Ready (z : Trial D) : Prop where
  fine : z.Fine
  space : z.spacing p.Q ≤ z.h

theorem ready : ∀ᶠ z in experiments D, p.Ready z :=
  ((fine_mesh D).and (spacing_cap (p.hk.trans p.hq))).mono fun _ h => ⟨h.1,h.2⟩

def loose (w : z.Paths) (i : Fin z.N) :=
  ∀ b, ¬crowded (z.tips b w) (z.spacing p.K) p.J (z.tips b w i)

def pool (w : z.Paths) := univ.filter (p.loose (z:=z) w)

theorem in_pool (w : z.Paths) (i) : i ∈ p.pool (z:=z) w ↔ p.loose (z:=z) w i :=
  mem_filter.trans (and_iff_right (mem_univ _))

def neighbors (w : z.Paths) (i : Fin z.N) := (p.pool (z:=z) w).filter fun j =>
  ∃ b, separation (z.tips b w i) (z.tips b w j) ≤ z.spacing p.Q

theorem near_self (w : z.Paths) {i} (hi : p.loose (z:=z) w i) : i ∈ p.neighbors (z:=z) w i := by
  refine mem_filter.mpr ⟨(p.in_pool (z:=z) w _).mpr hi,false,?_⟩
  rw [sep_self]
  exact zero_le_one.trans (z.spacing_min (p.hk.trans p.hq))

theorem near_symm (w : z.Paths) {i} (hi : p.loose (z:=z) w i) {j}
    (hj : j ∈ p.neighbors (z:=z) w i) : i ∈ p.neighbors (z:=z) w j := by
  obtain ⟨b,h⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨(p.in_pool (z:=z) w _).mpr hi,b,(sep_symm _ _).le.trans h⟩

theorem near_count (a : p.Ready z) (w : z.Paths) (i) : (p.neighbors (z:=z) w i).card ≤ p.degree := by
  let U := p.pool (z:=z) w
  let V (b) := nearby U (z.tips b w) (z.tips b w i) (z.spacing p.Q)
  have he : p.neighbors (z:=z) w i ⊆ V false ∪ V true := by
    intro j hj
    obtain ⟨h,b,hb⟩ := mem_filter.mp hj
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hb⟩)
  have hv (b) : ((V b).card:ℝ) ≤ 2000*p.J*(p.Q/p.K) :=
    z.crowd_degree p.hk p.hq ((z.spacing_le p.hk p.hq).trans a.space) p.hj.le
      (z.not_crowded_sparse _ fun j hj => ((p.in_pool (z:=z) w j).mp hj) b) _
  apply ((card_le_card he).trans (card_union_le _ _)).trans
  unfold degree
  apply Nat.le_succ_of_le
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add]
  exact (add_le_add (hv false) (hv true)).trans (by
    apply le_trans _ (Nat.le_ceil _);exact le_of_eq (by ring))

end Brush

end Dilute
