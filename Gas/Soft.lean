module

public import Gas.BulkLower

/-!
# Slow test functions on the lattice and their smoothed example
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Soft (u : ℝ) (p : Landscape L) : Prop where
  nn : ∀ x, 0 ≤ p x
  le : ∀ x, p x ≤ 1
  grad : ∀ x, fgrad p x ≤ 16*u*p x

def heatProbe (R : ℝ) (c x : Site L) := R^3/5 * walk L (R^2) c x

variable {u g β R D h : ℝ} {p : Landscape L}

theorem fgrad_scale (p : Landscape L) (b : ℝ) (x : Site L) :
    fgrad (fun y => b*p y) x = b^2 * fgrad p x := by
  simp only [fgrad,← mul_sub,mul_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem probe_soft (hr : 0 < R) (hl : R ≤ side L) (hu : 1 ≤ u*R^2) (c : Site L) :
    Soft u (heatProbe R c) := by
  have hn := walk_nonneg (sq_nonneg R) c
  have hp : 0 < R^3/5 := by positivity
  refine ⟨fun x => mul_nonneg hp.le (hn x),fun x => ?_,fun x => ?_⟩
  · apply (mul_le_mul_of_nonneg_left (heat_peak L hr hl le_rfl c x) hp.le).trans
    exact (by field_simp;norm_num : R^3/5*(5/R^3) ≤ 1)
  have hx := heat_profile_grad hr hl c x
  unfold heatProbe
  rw [fgrad_scale]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  have he : R^2*((R^3/5)^2*fgrad (walk L (R^2) c) x) ≤ 16*(R^3/5*walk L (R^2) c x) :=
    (mul_left_comm _ _ _).le.trans ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq
      (by field_simp;ring))
  linarith only [he,mul_le_mul_of_nonneg_right hu (mul_nonneg hp.le (hn x))]

theorem Soft.oscillation (a : Soft u p) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1/2) (x y : Site L) :
    b * |p y - p x| ≤ 1/2 := by
  have he : |p y - p x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [a.nn y,a.le x],by linarith only [a.nn x,a.le y]⟩
  exact (mul_le_of_le_one_right hb he).trans hu

theorem field_compare (N : ℕ) (g : ℝ) (hb : 0 < β) (w : Landscape L) :
    localMean N g β w w ≤
      pot (extH N g w) β - pot (extH N g (0 : Landscape L)) β := by
  have he := pot_comparison (ext_symm N g w) (ext_symm N g 0) hb
  rw [show extH N g 0 - extH N g w = -(diagonal (countW w)) by
    rw [ext_field N g w,sub_add_cancel_left],mul_neg,trace_neg,← testAvg,field_linear] at he
  unfold localMean
  linarith only [he]

theorem local_scale (N : ℕ) (g β : ℝ) (w p : Landscape L) (b : ℝ) :
    localMean N g β w (fun x => b*p x) = b * localMean N g β w p := by
  simp only [localMean,mul_assoc,mul_sum]

def probe (h D : ℝ) (c : Site L) := heatProbe (D^60*h) c

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem probe_softly (c : Site L) : Soft (g*rho L N) (probe h D c) := by
  apply probe_soft (zero_lt_one.trans_le a.width.1) a.width.2
  have hm : h ≤ D^60*h := le_mul_of_one_le_left a.hp.le (one_le_pow₀ a.d1)
  exact a.identity.symm.le.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ a.hp.le hm 2) a.u0.le))

theorem probe_floor (c : Site L) :
    let u := g*rho L N
    let w := fun x => u/D^10 * probe h D c x
    2*(2*(u/D^10))*(cellMass L N h/D^452) ≤
      pot (extH N g w) β - pot (extH N g (0 : Landscape L)) β := by
  intro u w
  have hd := a.d0
  have hp := a.hp
  have hr := a.ρ
  have hu : 0 < u := a.u0
  have hf := a.probe_softly c
  have hm := a.local_bound (w:=w) (fun x => mul_nonneg (by positivity) (hf.nn x))
    (fun x => mul_le_of_le_one_right (by positivity) (hf.le x)) c
  apply le_trans _ (field_compare N g a.warm w)
  rw [show w = fun x => u/D^10 * probe h D c x from rfl,local_scale,probe]
  unfold heatProbe
  rw [local_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (D^60*h)^3/5))
    (by positivity : 0 ≤ u/D^10))
  unfold cellMass
  field_simp
  linarith only [a.d_le (by decide : 182 ≠ 0),a.big]

end Bulk

end Dilute
