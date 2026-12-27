module

public import Gas.OneMode

/-!
# Uniform pointwise bounds on free low-energy eigenfunctions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {f : Config L k → ℝ} {μ D β R : ℝ}

theorem slope_eigen (he : pathGen L k 0 *ᵥ f = μ • f) (a : StepSet k) :
    pathGen L k 0 *ᵥ (fun X => slope f X a) = μ • (fun X => slope f X a) := by
  have hj (X : Config L k) (b : StepSet k) :
      jump (jump X a.1 a.2) b.1 b.2 = jump (jump X b.1 b.2) a.1 a.2 := by
    unfold jump;abel
  funext X
  have hd (b : StepSet k) :
      slope (fun Y => slope f Y a) X b = slope f X b - slope f (jump X a.1 a.2) b := by
    unfold slope;rw [hj];ring
  rw [free_action]
  simp only [hd,sum_sub_distrib,← free_action,he,Pi.smul_apply,smul_eq_mul]
  simp only [slope,mul_sub]

theorem free_evolve (he : pathGen L k 0 *ᵥ f = μ • f) (t : ℝ) :
    paths L k 0 t *ᵥ f = weight μ t • f := by
  let C : Matrix (Config L k) Unit ℝ := Matrix.of fun x _ => f x
  let A : SqR Unit := diagonal fun _ => μ
  have ha : Aᵀ = A := diagonal_transpose _
  have ht : pathGen L k 0 * C = C * A := by
    ext X i
    rw [show A = diagonal (fun _ : Unit => μ) from rfl,mul_diagonal,mul_comm]
    exact congrFun he X
  have h := evolution_intertwine (pathGen_symm _ _ _) ha C ht t
  have hh : thermal A t = diagonal (fun _ => weight μ t) := by
    have hu : (1 : SqR Unit)ᵀ * 1 = 1 := by simp
    have hx : A = 1 * diagonal (fun _ => μ) * (1 : SqR Unit)ᵀ := by simp [A]
    rw [thermal_form hu hx]
    simp
  rw [hh] at h
  funext X
  have hx := congrFun (congrFun h X) ()
  rw [mul_diagonal,mul_comm] at hx
  exact hx

def bandCost (D R : ℝ) (k : ℕ) := Real.exp R * ((6*D)^3)^k

theorem band_point (hd : 1 ≤ D) (hb : 0 < β) (ht : side L^2/(4*D) ≤ β)
    (hm : β * μ ≤ R) (he : pathGen L k 0 *ᵥ f = μ • f) (X : Config L k) :
    f X^2 ≤ bandCost D R k * meanSq f := by
  let P := paths L k 0 (β/2)
  have hp : P * Pᵀ = paths L k 0 β := by
    unfold P
    rw [paths_symm,paths,paths,
      ← thermal_add (pathGen_symm _ _ _),add_halves]
  have hh := sum_mul_sq_le_sq_mul_sq univ (P X) f
  have hw : ∑ Y, P X Y * f Y = weight μ (β/2) * f X := congrFun (free_evolve he _) X
  have ht' : (∑ Y, P X Y ^ 2) ≤ ((6*D)^3 / volume L)^k := by
    have h := congrFun (congrFun hp X) X
    rw [Matrix.mul_apply,paths_free hb] at h
    simp only [transpose_apply,← sq] at h
    exact h.le.trans (heat_tags hd ht X X)
  rw [hw,mul_pow,show weight μ (β/2)^2 = (Real.exp (β*μ))⁻¹ by
    rw [sq,← weight_add,add_halves,weight,neg_mul,Real.exp_neg],inv_mul_le_iff₀
      (Real.exp_pos _)] at hh
  refine hh.trans ((mul_le_mul (Real.exp_le_exp.mpr hm)
    (mul_le_mul_of_nonneg_right ht' (field_nn f)) (mul_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (field_nn f)) (Real.exp_pos _).le).trans_eq ?_)
  rw [bandCost,meanSq,div_pow,BH.mass]
  ring

def windowCost (D R : ℝ) (k : ℕ) := 1 + R + 4*bandCost D R k*(1+2*R)

theorem band_nonneg (hd : 1 ≤ D) (R : ℝ) (k : ℕ) : 0 ≤ bandCost D R k := by
  have := zero_le_one.trans hd
  unfold bandCost
  positivity

theorem window_one (hd : 1 ≤ D) (hr : 0 ≤ R) (k : ℕ) : 1 ≤ windowCost D R k := by
  have := band_nonneg hd R k
  unfold windowCost
  linarith [mul_nonneg this hr]

theorem window_slow (hd : 1 ≤ D) (hb : 0 < β) (ht : side L^2/(4*D) ≤ β)
    (hm : β * μ ≤ R) (he : pathGen L k 0 *ᵥ f = μ • f) (hn : 0 ≤ μ) (hv : meanSq f ≤ 4) :
    Slow β (windowCost D R k) μ f := by
  have hr := (mul_nonneg hb.le hn).trans hm
  have hc := band_nonneg hd R k
  refine ⟨⟨fun X => (band_point hd hb ht hm he X).trans ?_,?_⟩,?_,hn,he⟩
  · unfold windowCost
    linarith only [hr,hc,mul_nonneg hc hr,mul_le_mul_of_nonneg_left hv hc]
  · intro X
    have h := sum_le_sum (s := univ) fun a _ => band_point hd hb ht hm (slope_eigen he a) X
    rw [← mul_sum] at h
    have hf : (∑ a, meanSq (fun Y => slope f Y a)) = 2*μ*meanSq f := by
      simp only [meanSq,← sum_div]
      rw [sum_comm,free_energy,he,dotProduct_smul,smul_eq_mul,← field_mass,BH.mass]
      ring
    rw [hf] at h
    refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
    have h₁ := mul_le_mul hm hv (meanSq_nn f) hr
    unfold windowCost
    linarith only [hr,hc,mul_le_mul_of_nonneg_left h₁ hc]
  · unfold windowCost
    linarith only [hm,hc,mul_nonneg hc hr]

end Dilute
