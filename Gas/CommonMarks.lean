module

public import Gas.ReadMarks

/-!
# Two-stage marking supplies all the directed bundles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}

def firstRate (p : Brush D) := p.speed * (coreRate D / 2) / 2
def secondRate (p : Brush D) := p.speed * p.firstRate / 2

theorem core_pos (hd : 0 < D) : 0 < coreRate D := by unfold coreRate;positivity
theorem first_pos (p : Brush D) : 0 < p.firstRate :=
  half_pos (mul_pos p.yield_pos (half_pos (core_pos p.hd)))
theorem second_pos (p : Brush D) : 0 < p.secondRate := half_pos (mul_pos p.yield_pos p.first_pos)

variable {w v : z.Paths} {q : Cells z.L}

def plan (q : Cells z.L) (X : z.X) (T U : Finset (Fin z.N)) : Painting z.N q.n :=
  ⟨T,U,q.x ∘ X,q.y ∘ X⟩

abbrev left (a : p.Ready z) (q : Cells z.L) (w : z.Paths) := a.marks (q.cen ∘ q.x) w
abbrev right (a : p.Ready z) (q : Cells z.L) (w : z.Paths) := a.marks (q.cen ∘ q.y) w

def miss (p : Brush D) (z : Trial D) :=
  Real.exp (-(p.firstRate*z.loadB)) + Real.exp (-(p.secondRate*z.loadB))

theorem miss_nn (p : Brush D) (z : Trial D) : 0 ≤ p.miss z :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem Ample.pair (a : p.Ample d ε z w) (b : p.Ample d ε z v) (u : p.Ready z)
    (he : z.S.start w = z.S.start v) (hε : 4*ε ≤ coreRate D) (h : q.Fits D z.h)
    {x y : Site q.n} (hl : link x y) :
    let I := Painting.common (q.x ∘ z.S.start w) (q.y ∘ z.S.start w) x y
    (left u q w).avg (fun T => (right u q v).avg (fun U =>
      flag (hits (I ∩ T) U < p.secondRate*z.loadB))) ≤ p.miss z := by
  intro I
  let A := p.available z (q.cen ∘ q.x) w
  let B := p.available z (q.cen ∘ q.y) v
  let J := I ∩ A ∩ B
  have hh : coreRate D/2*z.loadB ≤ (J.card:ℝ) := a.reserve b he hε h hl
  have ha : Thick (left u q w) p.speed J :=
    u.thick _ _ (fun _ hi => (p.available_iff _ _ _ _).mp (mem_inter.mp (mem_inter.mp hi).1).2)
  have h1 := (ha.few (t:=p.firstRate*z.loadB)).trans
    (Real.exp_le_exp.mpr (show p.firstRate*z.loadB-p.speed*J.card ≤ -(p.firstRate*z.loadB)
      by unfold firstRate; linarith only [mul_le_mul_of_nonneg_left hh p.yield_pos.le]))
  apply le_trans (b:=(left u q w).avg fun T =>
    flag (hits J T < p.firstRate*z.loadB) + Real.exp (-(p.secondRate*z.loadB)))
  · apply Law.mono
    intro T
    by_cases ht : hits J T < p.firstRate*z.loadB
    · apply le_trans ((right u q v).mono (k:=fun _ => 1) (fun _ => flag_le _))
      rw [Law.const,show flag (hits J T < p.firstRate*z.loadB) = 1 by simp [flag,ht]]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [show flag (hits J T < p.firstRate*z.loadB) = 0 by simp [flag,ht],zero_add]
    have hb : Thick (right u q v) p.speed (J ∩ T) :=
      u.thick _ _ (fun _ hi => (p.available_iff _ _ _ _).mp (mem_inter.mp (mem_inter.mp hi).1).2)
    have hJ : J ∩ T ⊆ I ∩ T := fun _ hi =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp (mem_inter.mp hi).1).1).1,(mem_inter.mp hi).2⟩
    apply le_trans _ ((hb.few (t:=p.secondRate*z.loadB)).trans ?_)
    · exact Law.mono _ fun U => flag_mono (fun ho => lt_of_le_of_lt (hits_le hJ U) ho)
    rw [hits_card] at ht
    apply Real.exp_le_exp.mpr
    unfold secondRate
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt ht) p.yield_pos.le]
  rw [Law.add,Law.const]
  exact add_le_add h1 le_rfl

end Brush

end Dilute
