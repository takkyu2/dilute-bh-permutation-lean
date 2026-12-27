module

public import Gas.Ensemble

/-!
# Testing nearest-neighbour differences against a translated vector
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


theorem weak_step (x y z : ℝ) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) :
    z * (x-y) ≤ (y-a*x)^2/a/d + d*z^2 + |a-1| * x^2 + 2*(|a-1| * z^2) := by
  have h : z * (a*x-y) ≤ (y-a*x)^2/a/d + d*a*z^2 := by
    field_simp
    nlinarith only [sq_nonneg (2*(a*x-y) - a*d*z),sq_nonneg (a*d*z)]
  have ht : z * (x-a*x) ≤ |a-1| * (x^2+z^2) := by
    rw [show z * (x-a*x) = -(a-1) * (x*z) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+z)],by nlinarith [sq_nonneg (x-z)]⟩
  have hu : d * (a-1) ≤ |a-1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le).trans (mul_le_of_le_one_left (abs_nonneg _) hd')
  linarith only [h,ht,mul_le_mul_of_nonneg_right hu (sq_nonneg z)]

variable {ι : Type} [Fintype ι] {v : ι → Config L N → ℝ} {Z : ℝ} {p : Law (Config L N)}
  {g r C d : ℝ}

def stepCharge (g r : ℝ) (v : ι → Config L N → ℝ) (Z : ℝ) (i : Fin N) :=
  (∑ j, ∑ e, ∑ X, remEdge g r (v j) i e X) / Z

theorem charges (g r : ℝ) (v : ι → Config L N → ℝ) (Z : ℝ) :
    ∑ i, stepCharge g r v Z i = 2 * chargeMean g r v Z := by
  rw [chargeMean,← mul_div_assoc,mul_sum]
  simp only [remEnergy,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),stepCharge,← sum_div]
  rw [sum_comm]

theorem Ensemble.per_dir (a : Ensemble v Z p) (hg : 0 ≤ g) (hu : r^2 ≤ side L^2)
    (i : Fin N) (e : Dir) :
    (∑ j, ∑ X, remEdge g r (v j) i e X) / Z ≤ stepCharge g r v Z i :=
  div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    single_le_sum (f := fun e => ∑ X, remEdge g r (v j) i e X)
      (fun _ _ => sum_nonneg fun _ _ => remEdge_nn hg hu _ _ _ _) (mem_univ e)) a.pos.le


def disp (v : ι → Config L N → ℝ) (Z : ℝ) (i : Fin N) (z : Site L) :=
  (∑ j, ∑ X, v j X * (v j X - v j (X+Pi.single i z))) / Z

theorem disp_zero (v : ι → Config L N → ℝ) (Z : ℝ) (i : Fin N) : disp v Z i 0 = 0 := by
  simp [disp]

theorem disp_step (v : ι → Config L N → ℝ) (Z : ℝ) (i : Fin N) (z : Site L) (e : Dir) :
    disp v Z i (z+Dilute.shift L e) - disp v Z i z =
      (∑ j, ∑ X, v j (X+Pi.single i (-z)) * (v j X - v j (jump X i e))) / Z := by
  simp only [disp,← sub_div,← sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_left]
  congr 1
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [← sum_shift _ (Pi.single i z)]
  apply sum_congr rfl
  intro X _
  have he : (X+Pi.single i z+Pi.single i (-z) : Config L N) = X := by
    funext k
    by_cases h : k=i <;> simp [h]
  rw [he,Pi.single_add,← add_assoc]
  rfl

theorem Ensemble.test (a : Ensemble v Z p) (c : Local p C)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) (hd : 0 < d) (hd' : d ≤ 1)
    (i : Fin N) (e : Dir) (z : Site L) :
    disp v Z i (z+Dilute.shift L e) - disp v Z i z ≤
      stepCharge g r v Z i / d + d + 12*C*size L N g r C := by
  let D : Config L N := Pi.single i (-z)
  let F := fun X : Config L N => |factor g r X i e - 1|
  have h0 : p.avg F ≤ 4*C*size L N g r C := by
    simpa [F] using c.edge hg hr hu hs i e 0
  have hz : p.avg (fun X => F (X-D)) ≤ 4*C*size L N g r C := by
    have hn : (D : Config L N) = - Pi.single i z := by
      funext j
      by_cases h : j=i <;> simp [D,h]
    simpa only [hn,sub_neg_eq_add,F] using c.edge hg hr hu hs i e z
  rw [disp_step]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun j _ => sum_le_sum fun X _ =>
    weak_step (v j X) (v j (jump X i e)) (v j (X+D)) (factor_pos hg hu X i e) hd hd')
     a.pos.le).trans ?_
  simp only [sum_add_distrib,← sum_div,← mul_sum,add_div]
  rw [div_right_comm _ d, mul_div_assoc d, mul_div_assoc (2 : ℝ)]
  have hm : (∑ j, ∑ X, v j (X+D)^2) / Z = 1 := by
    simpa using a.shift (fun _ => 1) D |>.trans (p.const 1)
  rw [a.sum F,a.shift F D,hm]
  have hh := div_le_div_of_nonneg_right (a.per_dir hg hu i e) hd.le
  unfold remEdge at hh
  linarith only [hz,h0,hh]

end Dilute
