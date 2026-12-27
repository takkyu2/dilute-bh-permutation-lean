module

public import Gas.BulkDensity

/-!
# Testing the difference of two annihilators against the thermal state
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {β : ℝ}

theorem field_linear (N : ℕ) (g β : ℝ) (w v : Landscape L) :
    testAvg (N := N) g β w (countW v) = ∑ x, v x * occupationMean N g β w x := by
  simp only [occupationMean,oneBody,number,meanOp_diag,testAvg_diag,countW,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _


theorem reverse_cross (N : ℕ) (g : ℝ) (w : Landscape L) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ β) (x y : Site L) :
    0 ≤ (thermal (extH N g w) (β-r) *
      (ann N x * thermal (extH (N+1) g w) r * (ann N y)ᵀ)).trace := by
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_nonneg fun j _ => mul_nonneg (thermal_ext_nonneg g w (sub_nonneg.mpr hs) i j) ?_
  rw [Matrix.mul_apply]
  refine sum_nonneg fun z _ => mul_nonneg ?_ (ann_nonneg _ _ _)
  rw [Matrix.mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (ann_nonneg _ _ _) (thermal_ext_nonneg g w hr _ _)

theorem reverse_diff (N : ℕ) (g : ℝ) (w : Landscape L) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ β) (x y : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x - ann N y) β r ≤
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β r +
      reverseMass (extH (N+1) g w) (extH N g w) (ann N y) β r := by
  rw [reverseMass,reverseMass,reverseMass,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
  simp only [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  linarith only [reverse_cross N g w hr hs x y,reverse_cross N g w hr hs y x]

def spreadRate (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  bodyRate N g β w x x + bodyRate N g β w y y -
    (bodyRate N g β w x y + bodyRate N g β w y x)

theorem removal_difference (N : ℕ) (g : ℝ) (hb : 0 < β) (w : Landscape L)
    (r μ : ℝ) (x y : Site L) :
    (β-r) * (spreadRate N g β w x y - μ*spread (N+1) g β w x y) ≤
    Real.exp (β*increment N g β w - (β-r)*μ) *
      reverseMass (extH (N+1) g w) (extH N g w) (ann N x - ann N y) β r := by
  have hh := Gibbs_remove (ext_symm (N+1) g w) (ext_symm N g w) (ann N x-ann N y) hb r μ
  let f := meanOp (N+1) g β w
  have he : (ann N x-ann N y) * extH (N+1) g w -
      extH N g w * (ann N x-ann N y) = changeOne N g w x-changeOne N g w y := by
    rw [Matrix.sub_mul,Matrix.mul_sub,changeOne,changeOne]
    abel
  rw [he] at hh
  have h₁ : f ((ann N x-ann N y)ᵀ * (ann N x-ann N y)) =
      spread (N+1) g β w x y := by
    simp only [f,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,cre_ann,map_sub]
    have hs := oneBody_symm (N+1) g β w x y
    unfold spread occupationMean oneBody
    unfold oneBody at hs
    linarith only [hs]
  have h₂ : f ((ann N x-ann N y)ᵀ * (changeOne N g w x-changeOne N g w y)) =
      spreadRate N g β w x y := by
    simp only [f,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,map_sub,spreadRate,bodyRate]
    ring
  change (1-(β-r)*μ)*f _ + (β-r)*f _ ≤ _ at hh
  rw [h₁,h₂] at hh
  unfold increment
  linarith only [hh,spread_pos (N+1) g β w x y]


theorem block_diff (f : Site L → Site L → ℝ) (t : ℝ) :
    blockSum (walk L t) (fun x y => f x x + f y y - (f x y + f y x)) =
      2*((∑ x, f x x) - blockSum (walk L t) f) := by
  have hh := blockSum_rev (walk_T L t) f
  have hi : blockSum (walk L t) (fun x y => f x x) = ∑ x, f x x := by
    simp only [blockSum_eq,← sum_mul,walk_row,one_mul]
  have hj : blockSum (walk L t) (fun x y => f y y) = ∑ y, f y y := by
    rw [blockSum_rev (walk_T L t) (fun x _ => f x x)]
    exact hi
  simp only [blockSum_eq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hi hj hh ⊢
  linarith only [hi,hj,hh]

theorem block_spread (N : ℕ) (g β : ℝ) (w : Landscape L) (t : ℝ) :
    blockSum (walk L t) (spread N g β w) =
      2*(N - blockSum (walk L t) (oneBody N g β w)) := by
  have he := block_diff (oneBody N g β w) t
  rw [oneBody_trace] at he
  rw [← he]
  congr 1
  ext x y
  rw [spread,occupationMean,occupationMean,two_mul,oneBody_symm _ _ _ _ y x]


theorem rate_all (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∑ x, bodyRate N g β w x x = meanK (N+1) g β w +
      2*g * testAvg g β w (@pairs L (N+1)) + testAvg (N := N+1) g β w (countW w) := by
  have he (x : Site L) : bodyRate N g β w x x =
      (lap L *ᵥ oneBody (N+1) g β w x) x + g*contactMean (N+1) g β w x +
        w x * occupationMean (N+1) g β w x := by
    rw [bodyRate,change_eq,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,ann_contact]
    simp only [Matrix.mul_sum,Matrix.mul_add,cre_ann,map_sub,map_add,map_smul,smul_eq_mul,
      map_sum,meanOp_diag,lap_vec,oneBody,contactMean,occupationMean]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,contactMean_sum,← lap_block,block_kinetic,
    field_linear]
  ring

end Dilute
