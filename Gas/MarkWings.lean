module

public import Gas.Select

/-!
# The repulsive mark law for a complete wing
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
instance film_nonempty (L n : ℕ) : Nonempty (Film L n) := by
  induction n with
  | zero => exact ⟨(0:Site L)⟩
  | succ n ih =>
    obtain ⟨x⟩ := ih
    exact ⟨(((0:Site L), (0:Site L)),x)⟩

namespace Brush
variable (p : Brush D) (z : Trial D)

variable (c : z.Point → z.Point) (w : z.Paths) (u : Fin z.N → Bool)

def base (i : Fin z.N) :=
  z.ray (z.S.start w i) (z.S.finish w i) p.H w (p.selected z c w u)ᶜ

def data (a : p.Ready z) : GasData (Fin z.N) z.Path where
  I := p.selected z c w u
  c := z.S.cost
  top := p.base z c w u
  ε := z.rowBill p.H (z.S.start w) (z.S.finish w)
  t := p.budget
  C := wingPeak D
  small := p.budget_pos
  cap := wingPeak_pos p.hd
  repel := z.S.repels
  swap := two_symm _ _ _ _
  bills := z.rowBill_nn p.hh.le _ _
  symm := z.rowBill_symm _ _ _
  total _ hi := (z.row_total (X:=z.S.start w) (Y:=z.S.finish w) p.hh.le (p.hk.trans p.hq)
    a.space (p.separated z c w u false) (p.separated z c w u true) hi).trans p.row
  nonneg _ _ := z.ray_nn _ _ _ _ _
  floor i hi := by
    have he := (p.accepted z c w u i hi).2.2.2
    rw [budget,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
    exact a.fine.ray_lower (by linarith only [p.hr]) (p.close z c w u hi) p.motion p.hm.le w _
      (he false) (he true)
  peak _ _ := a.fine.ray_upper _ _ _ _ _
  mean i hi j hj ne x hx := by
    obtain ⟨h1,h2,h3⟩ := z.ray_support hx
    have hs := zero_lt_one.trans_le (z.spacing_min (p.hk.trans p.hq))
    have hX : 0 < separation (z.S.start w i) (z.S.src x) := by
      rw [h1];exact hs.trans (p.separated z c w u false i hi j hj ne)
    have hY : 0 < separation (z.S.finish w i) (z.S.dst x) := by
      rw [h2];exact hs.trans (p.separated z c w u true i hi j hj ne)
    have hh := a.fine.ray_meets w (p.selected z c w u)ᶜ hX hY h3
    rw [h1,h2] at hh
    exact hh

variable {p z}
namespace Ready
variable (a : p.Ready z)
def marks (c : z.Point → z.Point) (w : z.Paths) :=
  (toss (Fin z.N)).mix fun u => (p.data z c w u a).law

include a in
theorem thick {S : Finset (Fin z.N)} (h : ∀ i ∈ S, p.usable z c w i) :
    Thick (a.marks c w) p.speed S := by
  refine from_solo (p.neighbors (z:=z) w) p.degree p.degree_pos (p.near_count a w)
    (fun _ hi => p.near_self (z:=z) w (h _ hi).1)
    (fun _ hi _ hj => p.near_symm (z:=z) w (h _ hi).1 hj)
    (fun u => p.data z c w u a) p.chance_pos (fun _ => rfl) ?_
  exact fun u _ hi hu => p.picks z c w u (h _ hi) hu
end Ready
end Brush

end Dilute
