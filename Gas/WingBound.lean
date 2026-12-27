module

public import Gas.Padding

/-!
# The one-window functional bound in terms of a weighted free mass
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {h D g β s : ℝ}

theorem halo_route (hh : 0 < h) (c x u : Site L) :
    halo (2*h) x u ≤ halo (8*h) c x * spread h c u := by
  rw [halo,halo,spread,← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith only [sep_triangle c u x,sep_symm u x,sep_nn x u]

theorem pad_entry {P F : Orb L} (x y : Site L) :
    (P*F*P) x y = ∑ v, ∑ u, P x u * F u v * P v y := by
  simp only [Matrix.mul_apply,sum_mul]

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem wing_route (c x u : Site L) :
    walk L (2*tickSpan h D) x u ≤ peakCost D/h^3 * (halo (8*h) c x * spread h c u) := by
  have hd := a.d0
  have hh := a.hp
  exact (a.wing_decay x u).trans (mul_le_mul_of_nonneg_left (halo_route hh c x u)
    (by unfold peakCost;positivity))

theorem pad_cost (c : Site L) {F : Orb L} (hf : ∀ x y, 0 ≤ F x y)
    (hm : feeMass h c F ≤ s/wingPrice D*h^3) (x y : Site L) :
    (walk L (2*tickSpan h D)*F*walk L (2*tickSpan h D)) x y ≤
      allowance L N g D s (10^8*h^3) (6*tickSpan h D) * halo (8*h) c x * halo (8*h) c y := by
  have hd := a.d0
  have hh := a.hp
  let b := peakCost D/h^3
  let p := halo (8*h) c
  have hn : 0 ≤ b := by unfold b peakCost;positivity
  have hg : 0 ≤ 2*tickSpan h D := mul_nonneg zero_le_two a.span_pos.le
  rw [pad_entry]
  calc
    _ ≤ b^2 * p x * p y * feeMass h c F := by
      simp only [feeMass,mul_sum]
      refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
      rw [walk_symm _ v y]
      apply (mul_le_mul (mul_le_mul_of_nonneg_right (a.wing_route c x u) (hf u v))
        (a.wing_route c y v) (walk_nonneg hg _ _)
        (mul_nonneg (mul_nonneg hn (mul_nonneg (halo_pos _ _ _).le (spread_pos _ _ _).le))
          (hf _ _))).trans_eq
      unfold b p;ring
    _ ≤ b^2 * p x * p y * (s/wingPrice D*h^3) := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg (sq_nonneg _) (halo_pos _ _ _).le) (halo_pos _ _ _).le)
    _ = _ := by
      have he : 6*tickSpan h D*(D^14*(g*rho L N)) = 6*D^12 := by
        calc
          _ = (6*D^12)*(h^2*(g*rho L N)) := by unfold tickSpan;field_simp
          _ = _ := by rw [a.identity,mul_one]
      have hp : 0 < peakCost D := by unfold peakCost;positivity
      rw [allowance,he,Real.exp_neg]
      unfold b wingPrice p
      field_simp

theorem wing_test (hs : 0 < s) (hs' : 2*s ≤ 1/D^2) :
    ∀ᶠ n in atTop, ∀ (c : Site L) (f : DoubleFilm L n → ℝ), (∀ i, 0 ≤ f i) →
      feeMass h c ((wing L a.coupling.le h D n).single (fun i => Real.exp (f i)-1)) ≤
        s/wingPrice D*h^3 →
      wingCut (wing L a.coupling.le h D n) (gapKernel L N g β h D)
        (fun w => Real.exp (∑ i, f (w i))) ≤
        6*((N:ℝ)+1)*totalMass L N g β * Real.exp (s*wingExponent D*cellMass L N h) := by
  have hh := a.hp
  filter_upwards [Filter.eventually_all.mpr (fun c => a.path_mgf a.buffered_window
    (a.halo_test c) hs hs' (a.halo_cap c) (by positivity)),eventually_gt_atTop 0] with n hn hn'
  intro c f hf hm
  let S := wing L a.coupling.le h D n
  let F := fun i => Real.exp (f i)-1
  have hf' (i) : 0 ≤ F i := sub_nonneg.mpr (Real.one_le_exp (hf i))
  have hx := hn c (fun i => f i.1.2) (fun _ => hf _) (by
    intro x y
    rw [buffered_single _ F,wing_single _ _ _ _ hn']
    exact a.pad_cost c (S.single_nn hf') hm x y)
  have he := buffered_cut S (gapKernel L N g β h D) (fun w => Real.exp (∑ i, f (w i)))
  apply le_trans (le_trans he.symm.le hx)
  rw [norm_eq,markBudget,softBudget,wingExponent,cellMass,
    show s*(8*(D^17*rho L N)*(10^8*h^3))=s*(8*D^17*10^8)*(rho L N*h^3) by ring]
  exact le_of_eq (by ring)

end Bulk

end Dilute
