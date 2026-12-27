module

public import Gas.Wing

/-!
# Buffering a one-path measurement at both ends of a wing
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {h D g β : ℝ}

def wingCut (S : Segment L Ω) (U : Raw L N) :=
  cut S (outsideW S U * S.matrix N)

theorem buffered_cut (S : Segment L Ω) (U : Raw L N) (F : Family Ω N → ℝ) :
    cut (buffered S) (U * S.matrix N) (fun a => F (Prod.snd ∘ (Prod.fst ∘ a))) =
      wingCut S U F := by
  rw [cut_def,buffered,Segment.measure_first _ _ (fun a => F (Prod.snd ∘ a)),
    Segment.measure_second,wingCut,cut_def,outsideW]
  simp only [Matrix.mul_assoc]
  rw [(matrix_relabel S).rotate]
  simp only [Matrix.mul_assoc]

theorem buffered_single (S : Segment L Ω) (f : Ω → ℝ) :
    (buffered S).single (fun a => f a.1.2) =
      S.single (fun _ => 1) * S.single f * S.single (fun _ => 1) := by
  simpa [buffered,← S.link_single S (fun _ => 1) f] using
    (S.link S).link_single S (fun a => 1*f a.2) (fun _ => 1)

def spread (h : ℝ) (c x : Site L) := Real.exp (separation c x/(8*h))
def feeMass (h : ℝ) (c : Site L) (Q : Orb L) :=
  ∑ y, ∑ x, spread h c x * spread h c y * Q x y

def peakCost (D : ℝ) := 100000 * D^3
def wingPrice (D : ℝ) := 10^8 * peakCost D^2 * Real.exp (6*D^12)
def wingExponent (D : ℝ) := 8*D^17*10^8

theorem wingPrice_pos (hd : 0 < D) : 0 < wingPrice D := by unfold wingPrice peakCost;positivity

theorem spread_pos (h : ℝ) (c x : Site L) : 0 < spread h c x := Real.exp_pos _

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem halo_test (c : Site L) : Soft (g*rho L N) (halo (8*h) c) := by
  apply halo_soft (by linarith only [a.big,a.h1])
  linarith only [a.identity]

theorem halo_cap (c : Site L) : (∑ y, halo (8*h) c y) ≤ 10^8*h^3 :=
  (halo_sum (by linarith only [a.big,a.h1] : 1 ≤ 8*h) c).trans (by linarith only [pow_pos a.hp 3])

theorem wing_decay (x y : Site L) :
    walk L (2*tickSpan h D) x y ≤ peakCost D/h^3 * halo (2*h) x y := by
  have hh := a.hp
  have hd := a.d0
  have ht := a.span_pos
  let r := Real.sqrt (2*tickSpan h D)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r^2 = 2*tickSpan h D := Real.sq_sqrt (by positivity)
  have hs : r ≤ h := le_of_sq_le_sq (by linarith only [hr',a.span_cap,ht]) hh.le
  have hR : h/D ≤ r := le_of_sq_le_sq (show tickSpan h D ≤ r^2 by linarith only [hr',ht]) hr.le
  have ha : 2*(1/(2*h)) = 1/h := by field_simp
  have he := heat_decay (show 0 ≤ 2*tickSpan h D by positivity) hr
    (by linarith only [hr']) (hs.trans a.fits) (a:=1/(2*h)) (by positivity)
    (by rw [ha,div_le_iff₀ hh]; linarith only [a.h1,a.big])
    (by rw [ha,one_div,inv_mul_le_iff₀ hh,mul_one];exact hs) hr'.symm.le x y
  apply he.trans
  rw [one_div,inv_mul_eq_div,halo]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [peakCost,mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (div_pos hh hd) 3) (pow_le_pow_left₀ (div_pos hh hd).le hR 3))
  exact le_of_eq (by field_simp)

end Bulk

end Dilute
