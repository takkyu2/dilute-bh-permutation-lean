module

public import Gas.Green
public import Gas.Canonical

/-!
# A two-label form inequality with no independence assumption
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

theorem ground_form {ι : Type} [Fintype ι] {A : SqR ι} (hs : Aᵀ = A)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (v : ι → ℝ) :
    (∑ i, (A *ᵥ u) i * v i ^ 2 / u i) ≤ v ⬝ᵥ A *ᵥ v := by
  let w (i j : ι) := A i j * u j * v i ^ 2 / u i
  let r (i j : ι) := v i * (A i j * v j)
  have ht (i j : ι) : w i j + w j i ≤ 2 * r i j := by
    have he : A j i = A i j := congrFun (congrFun hs i) j
    unfold w r
    rw [he]
    have hi := hu i
    have hj := hu j
    by_cases hij : i = j
    · subst j
      field_simp
      exact le_of_eq (by ring)
    have h := mul_nonpos_of_nonpos_of_nonneg (ho _ _ hij)
      (sq_nonneg (u j * v i - u i * v j))
    field_simp
    linarith only [h]
  have he : (∑ i, (A *ᵥ u) i * v i ^ 2 / u i) = ∑ i, ∑ j, w i j := by
    simp only [w,mulVec,dotProduct,sum_mul,sum_div]
  have hr : v ⬝ᵥ A *ᵥ v = ∑ i, ∑ j, r i j := by
    simp only [r,mulVec,dotProduct,mul_sum]
  have ht' := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ht i j
  simp only [sum_add_distrib,← mul_sum] at ht'
  rw [sum_comm (f := fun i j => w j i)] at ht'
  rw [he,hr]
  linarith

theorem slot_off (i : Fin N) (X Y : Config L N) (h : X ≠ Y) :
    slot i (lap L) X Y ≤ 0 := by
  rw [slot_entry]
  split
  next hd =>
    have hn : X i ≠ Y i := by
      intro he
      rw [← he,Function.update_eq_self] at hd
      exact h hd
    rw [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hn,smul_zero]
    exact sub_nonpos.mpr (neighbors_nonneg _ _)
  exact le_rfl

def tagEnergy (i : Fin N) (v : Config L N → ℝ) := v ⬝ᵥ slot i (lap L) *ᵥ v

theorem tag_nn (i : Fin N) (v : Config L N → ℝ) : 0 ≤ tagEnergy i v := by
  have hz : slot i (lap L) *ᵥ (fun _ => 1) = 0 := by
    funext X
    rw [slot_apply]
    exact congrFun (lap_zero L) (X i)
  have h := ground_form (A := slot i (lap L)) (by rw [slot_transpose,lap_symm])
    (slot_off i) (fun _ => zero_lt_one) v
  simpa only [tagEnergy,hz,Pi.zero_apply,zero_mul,zero_div,sum_const_zero] using h

def diagonalFee (n : ℕ) (t : ℝ) (X : Config L N) :=
  ∑ i, ∑ j, green n t (X i) (X j)

variable {n : ℕ} {t : ℝ}

theorem Half.one_pair (a : Half L n t) (i j : Fin N) (v : Config L N → ℝ) :
    (∑ X, green n t (X i) (X j) * v X ^ 2) ≤
      (if i = j then BH.mass v else 0) +
      (3/4 * side L) * (tagEnergy i v + damp L * BH.mass v) := by
  have hl := side_pos L
  have hd := damp_pos L
  have hm : 0 ≤ BH.mass v := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      (add_nonneg (tag_nn _ _) (mul_nonneg hd.le hm)))
    exact sum_le_sum fun X _ => mul_le_of_le_one_left (sq_nonneg _) (a.green_le _ _)
  rw [ite_eq_right hij, zero_add]
  let u (X : Config L N) := resolvent n t (X i) (X j)
  let A := slot i (lap L)
  have hu (X) : 0 < u X := a.resolvent_pos _ _
  have he (X : Config L N) : damp L * u X + (A *ᵥ u) X = green n t (X i) (X j) := by
    unfold A u
    rw [slot_apply]
    simp only [Function.update_self,Function.update_of_ne (Ne.symm hij)]
    exact resolvent_eq _ _ _ _
  have h1 (X : Config L N) :
      green n t (X i) (X j) * v X ^ 2 ≤ 3/4 * side L *
        ((A *ᵥ u) X * v X ^ 2 / u X + damp L * v X ^ 2) := by
    have hx := hu X
    calc
      _ = u X * (green n t (X i) (X j) * v X ^ 2 / u X) := by field_simp
      _ ≤ 3/4 * side L * (green n t (X i) (X j) * v X ^ 2 / u X) :=
        mul_le_mul_of_nonneg_right (a.resolvent_le _ _)
          (div_nonneg (mul_nonneg (green_nn n a.pos.le _ _) (sq_nonneg _)) hx.le)
      _ = _ := by rw [← he]; field_simp; ring
  have h2 := ground_form (A := A) (by unfold A; rw [slot_transpose,lap_symm])
    (slot_off i) hu v
  apply (sum_le_sum (s := univ) fun X _ => h1 X).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add_left h2 _) (by positivity)

theorem Half.form (a : Half L n t) (v : Config L N → ℝ) :
    (∑ X, diagonalFee n t X * v X ^ 2) ≤
      N * BH.mass v + N * (3/4 * side L) *
        (v ⬝ᵥ tier N (lap L) *ᵥ v + N * damp L * BH.mass v) := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => a.one_pair i j v
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true,← mul_sum] at h
  simp only [diagonalFee,sum_mul]
  rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  apply h.trans_eq
  simp only [tier,sum_mulVec,dotProduct_sum,tagEnergy]
  ring

end Dilute
