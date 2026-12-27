module

public import Gas.EdgeTest

/-!
# Averaging discrete displacements to test the zero momentum mode
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


theorem shift_bound (f : Site L → ℝ) {A : ℝ} (ha : 0 ≤ A) (h0 : f 0 = 0)
    (h : ∀ z j, f (z+step L j) - f z ≤ A) (x : Site L) :
    f x ≤ 3*side L*A := by
  have hm (z : Site L) (j : Axis) (m : ℕ) :
      f (z+m • step L j) ≤ f z + m*A := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul,← add_assoc, Nat.cast_succ]
      linarith only [ih,h (z+m • step L j) j]
  let w := fun j => (x j).val • step L j
  have he (z : Site L) (j : Axis) : f (z+w j) ≤ f z + side L*A := by
    refine (hm z j (x j).val).trans ?_
    gcongr
    unfold side
    exact_mod_cast (x j).val_lt.le
  have hz := he 0 0
  rw [h0,zero_add] at hz
  conv_lhs =>
    rw [show x = w 0 + w 1 + w 2 by simpa only [w,Fin.sum_univ_three] using (sum_steps x).symm]
  linarith only [hz,he (w 0) 1,he (w 0+w 1) 2]

def flat (L : ℕ) : Orb L := Matrix.of fun _ _ => (volume L)⁻¹

def excited (L : ℕ) (i : Fin N) : Raw L N := 1 - slot i (flat L)

theorem flat_action (i : Fin N) (v : Config L N → ℝ) (X : Config L N) :
    (slot i (flat L) *ᵥ v) X = (∑ z : Site L, v (X + Pi.single i z)) / volume L := by
  simp only [slot_apply,flat,of_apply,← mul_sum,div_eq_inv_mul]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addLeft (X i)) _ _ fun z => by
    simp only [Equiv.coe_addLeft,update_add]).symm

theorem excited_action (i : Fin N) (v : Config L N → ℝ) (X : Config L N) :
    (excited L i *ᵥ v) X = (∑ z : Site L, (v X - v (X + Pi.single i z))) / volume L := by
  rw [excited,sub_mulVec,Pi.sub_apply,one_mulVec,flat_action,sum_sub_distrib,sub_div,
    sum_const,card_univ,nsmul_eq_mul,show (Fintype.card (Site L):ℝ) = volume L by rfl,mul_div_cancel_left₀ _ (volume_pos L).ne']

variable {ι : Type} [Fintype ι] {v : ι → Config L N → ℝ} {Z : ℝ} {p : Law (Config L N)}
  {g r C d : ℝ}

theorem excited_disp (v : ι → Config L N → ℝ) (Z : ℝ) (i : Fin N) :
    form v Z (excited L i) = (∑ z, disp v Z i z) / volume L := by
  simp only [form,dotProduct,excited_action,← mul_div_assoc,mul_sum,← sum_div,disp]
  rw [div_right_comm,sum_comm (s := (univ : Finset (Site L)))]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [sum_comm]


def depletion (v : ι → Config L N → ℝ) (Z : ℝ) :=
  ∑ i, form v Z (excited L i)

theorem Ensemble.vacancies (a : Ensemble v Z p) (c : Local p C)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) (hd : 0 < d) (hd' : d ≤ 1) :
    depletion v Z ≤
      3*side L*(2*chargeMean g r v Z / d + N*d + N*(12*C*size L N g r C)) := by
  let A := 2*chargeMean g r v Z / d + N*d + N*(12*C*size L N g r C)
  let f (x) := ∑ i, disp v Z i x
  have hc : 0 ≤ C := zero_le_one.trans c.one
  have hp : 0 ≤ chargeMean g r v Z :=
    div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => remEdge_nn hg hu _ _ _ _) zero_le_two) a.pos.le
  have hA : 0 ≤ A := by
    have := size_nn L N hg hr hc
    unfold A
    positivity
  have he (z : Site L) (j : Axis) : f (z+step L j) - f z ≤ A := by
    have h := sum_le_sum (s := univ) fun i _ => a.test c hg hr hu hs hd hd' i (j,true) z
    simpa only [f,A, Dilute.shift,ite_true,sum_sub_distrib,sum_add_distrib,← sum_div,
      charges,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  simp only [depletion,excited_disp,← sum_div]
  rw [sum_comm,div_le_iff₀ (volume_pos L)]
  refine (sum_le_sum fun x _ => shift_bound f hA (by simp [f,disp_zero]) he x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

end Dilute
