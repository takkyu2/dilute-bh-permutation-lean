module

public import Gas.CommonMarks

/-!
# A union bound on all directed links before averaging the paths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}

def joint {α β : Type} [Fintype α] [Fintype β] (a : Law α) (b : Law β) : Stat (α × β) where
  toFun f := a.avg fun u => b.avg fun v => f (u,v)
  map_add' f g := by simp only [Pi.add_apply,Law.add]
  map_smul' c f := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Law.smul]

theorem joint_mono {α β : Type} [Fintype α] [Fintype β] (a : Law α) (b : Law β) :
    Monotone (joint a b) :=
  fun _ _ he => a.mono fun u => b.mono fun v => he (u,v)

variable {w v : z.Paths} {q : Cells z.L}

abbrev failure (p : Brush D) (d : ℝ) (z : Trial D) (q : Cells z.L)
    (X : z.X) (T U : Finset (Fin z.N)) :=
  ¬(plan (z:=z) q X T U).Loaded (p.secondRate*z.loadB) (d*z.loadB)

def risk (p : Brush D) (z : Trial D) (q : Cells z.L) := volume q.n ^ 2 * p.miss z

theorem risk_nn (p : Brush D) (z : Trial D) (q : Cells z.L) : 0 ≤ p.risk z q :=
  mul_nonneg (sq_nonneg _) (p.miss_nn z)

theorem Ample.loaded (a : p.Ample d ε z w) (b : p.Ample d ε z v) (u : p.Ready z)
    (he : z.S.start w = z.S.start v) (hε : 4*ε ≤ coreRate D) (h : q.Fits D z.h) :
    (left u q w).avg (fun T => (right u q v).avg (fun U =>
      flag (p.failure d z q (z.S.start w) T U))) ≤ p.risk z q := by
  let X := z.S.start w
  let E := joint (left u q w) (right u q v)
  let f := fun (r : Site q.n × Site q.n) (A : Finset (Fin z.N) × Finset (Fin z.N)) =>
    link r.1 r.2 ∧ hits (Painting.common (q.x ∘ X) (q.y ∘ X) r.1 r.2 ∩ A.1) A.2 <
      p.secondRate * z.loadB
  have hf (r) : E.onEvent (f r) ≤ p.miss z := by
    by_cases hl : link r.1 r.2
    · exact (Stat.event_le E (joint_mono _ _) (p:=f r)
        (q:=fun A => hits (Painting.common (q.x ∘ X) (q.y ∘ X) r.1 r.2 ∩ A.1) A.2 <
          p.secondRate*z.loadB) (fun _ hh => hh.2)).trans (a.pair b u he hε h hl)
    have hh : (fun A => flag (f r A)) = 0 := by ext; simp [f,hl,flag]
    rw [Stat.onEvent,hh,map_zero]
    exact p.miss_nn z
  apply le_trans (Stat.event_cover E (joint_mono _ _) univ f
    (fun A => p.failure d z q X A.1 A.2) ?_)
  · apply le_trans (sum_le_sum fun r _ => hf r)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,risk,volume,sq]
  intro A ha
  by_contra! hh
  apply ha
  refine ⟨a.bounds (q:=q) q.x h.first,a.bounds (q:=q) q.y h.second,?_⟩
  intro x y hl
  exact le_of_not_gt fun he => hh (x,y) (mem_univ _) ⟨hl,he⟩

end Brush

end Dilute
