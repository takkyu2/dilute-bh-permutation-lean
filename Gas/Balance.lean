module

public import Gas.Resample

/-!
# Pathwise balance when resampling the full selection
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush
variable (p : Brush D) (z : Trial D)

variable (c : z.Point → z.Point) (w : z.Paths) (u : Fin z.N → Bool)

def exterior (I : Finset (Fin z.N)) :=
  (∏ i ∈ Iᶜ, z.S.w (w i)) * Real.exp (-Marks.pair z.S.cost Iᶜ w)

variable {p z w c u} {I : Finset (Fin z.N)} {v : z.Paths} {σ : Perm z.N}

theorem Rewire.exterior_eq (h : p.Rewire z c w I σ v) :
    exterior z v I = exterior z w I :=
  weight_congr z.S.cost (d:=fun _ => z.S.w) (e:=fun _ => z.S.w)
    (fun _ _ => rfl) (fun j hj => h.fixed j (mem_compl.mp hj))

theorem value_factor (hw : I = p.selected z c w u) :
    (z.h^3)^I.card*z.S.value w =
      exterior z w I * Marks.weight z.S.cost (p.base z c w u) I w := by
  let d (i : Fin z.N) := ∑ j ∈ Iᶜ, z.S.cost (w i) (w j)
  have he : (∏ i ∈ I, p.base z c w u i (w i)) =
      (∏ i ∈ I, z.h^3 * z.S.w (w i) * Real.exp (-d i)) := by
    apply prod_congr rfl
    intro i hi
    have hh := (p.accepted z c w u i (hw ▸ hi)).2.2.1
    simp [base,← hw,ray,flag,hh,Segment.trialPath,Segment.start,Segment.finish,d]
  have hs := pair_split (c:=z.S.cost) (two_symm _ _ _ _) (disjoint_compl_right (a:=I)) w
  rw [union_compl] at hs
  change pairSum z.S.cost w = Marks.pair z.S.cost I w + Marks.pair z.S.cost Iᶜ w + ∑ i ∈ I, d i at hs
  rw [exterior,Marks.weight,he,prod_mul_distrib,prod_mul_distrib,prod_const,← Real.exp_sum,
    sum_neg_distrib,Segment.value,hs,← prod_mul_prod_compl I,neg_add,neg_add,
    Real.exp_add,Real.exp_add]
  ring

theorem patch_equal {r : z.Paths} (hv : v = patch I r w) (f : Fin z.N → z.Path → ℝ) :
    Marks.weight z.S.cost f I r = Marks.weight z.S.cost f I v :=
  weight_congr _ (fun _ _ => rfl) fun _ hi => by rw [hv,patch_yes hi]

theorem Rewire.balance {r : z.Paths} (h : p.Rewire z c w I σ v) (hv : v = patch I r w)
    (hw : I = p.selected z c w u) :
    z.S.value w * Marks.weight z.S.cost (p.deal z w I σ) I r =
      z.S.value v * Marks.weight z.S.cost (p.deal z v I σ.symm) I (patch I w r) := by
  have hb := h.back (fun _ hi => (p.accepted z c w u _ (hw ▸ hi)).2.2.1)
  have hh := h.equal hw
  rw [h.next hw,hb.next hh,patch_equal hv]
  have ht : Marks.weight z.S.cost (p.base z c w u) I (patch I w r) =
      Marks.weight z.S.cost (p.base z c w u) I w :=
    weight_congr _ (fun _ _ => rfl) fun _ hi => patch_yes hi _ _
  rw [ht]
  apply mul_left_cancel₀ (pow_ne_zero I.card (pow_ne_zero 3 z.a.hp.ne'))
  rw [← mul_assoc,← mul_assoc,value_factor hw,value_factor hh,h.exterior_eq]
  ring

end Brush

end Dilute
