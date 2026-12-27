module

public import Gas.DetEnergy
public import Gas.DetLaw

/-!
# A diagonal bound without assuming irreducibility of the surviving graph
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def Resistance (c : α → V) (D : Finset α) (π : Equiv.Perm α) (C : ℝ) (v : V) :=
  0 < ((pool c D v).card:ℝ) ∧ ∀ y : V → ℝ,
    ((pool c D v).card:ℝ) * (y v)^2 ≤ C * energy π (extend c D y)

variable {c : α → V} {D : Finset α} {C : ℝ} {v : V} {q : V → ℝ}
variable (hr : Resistance c D π C v) (hc : 0 ≤ C)
variable (hq : ∀ z, q z ∈ Set.Icc (0:ℝ) 1) (hv : q v = 1)

omit [Fintype V] in
theorem pulse_dot (t : ℝ) (y : V → ℝ) :
    extend c D y ⬝ᵥ (t • pulse c D v) = ((pool c D v).card:ℝ) * (y v * t) := by
  have h (i) : extend c D y i * (t • pulse c D v) i =
      if c i = v ∧ i ∈ D then y v * t else 0 := by
    by_cases hi : i ∈ D
    · by_cases he : c i = v <;> simp [extend,pulse,flag,in_pool,hi,he]
    simp [extend,hi]
  rw [dotProduct]
  simp only [h,← sum_filter,sum_const,nsmul_eq_mul]
  congr 3
  ext i
  simp [in_pool,and_comm]

include hr hc hq hv

theorem Resistance.estimate {u : α → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (he : killed c D π q *ᵥ u = t • pulse c D v) :
    t - averageRow c D π v ⬝ᵥ u ∈ Set.Icc (0:ℝ) (4*C*t) := by
  let b (z : V) := if z = v then t else 0
  have hb : t • pulse c D v = extend c D b := by
    ext i
    by_cases hi : i ∈ D <;> by_cases hh : c i = v <;> simp [pulse,b,extend,flag,in_pool,hi,hh]
  let y (z : V) := b z - q z * (averageRow c D π z ⬝ᵥ u)
  have hu : u = extend c D y := flatten c D π q u b (he.trans hb)
  have hx := lower_energy c D π hq hu
  rw [he,hu,pulse_dot] at hx
  have h1 := (hr.2 y).trans (mul_le_mul_of_nonneg_left hx hc)
  have h2 : y v^2 ≤ 4*C*t*y v := by
    apply le_of_mul_le_mul_left _ hr.1
    exact h1.trans_eq (by ring)
  rw [show t - averageRow c D π v ⬝ᵥ u = y v by simp [y,b,hv]]
  have h3 : 0 ≤ 4*C*t := by positivity
  constructor
  · by_contra! h
    nlinarith only [h,h2,mul_nonpos_of_nonneg_of_nonpos h3 h.le]
  by_contra! h
  nlinarith only [h2,mul_pos (sub_pos.mpr h) (lt_of_le_of_lt h3 h)]

theorem Resistance.factor (r : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) (4*C),
      (killed c D π (Function.update q v r)).det =
        (killed c D π q).det * (r+(1-r)*s) := by
  let A := killed c D π q
  let b := pulse c D v
  rw [killed_change,hv]
  by_cases h : A.det = 0
  · obtain ⟨u,hn,hu⟩ := exists_mulVec_eq_zero_iff.mpr h
    have he := hr.estimate hc hq hv (t:=0) le_rfl (u:=u) (by rw [zero_smul];exact hu)
    simp only [Set.mem_Icc,mul_zero,zero_sub,neg_nonneg,neg_nonpos] at he
    have hz := le_antisymm he.1 he.2
    refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
    change (A + _).det = A.det * _
    rw [h,zero_mul]
    apply zero_kernel _ hn
    ext i
    rw [add_mulVec,Pi.add_apply,hu,outer_vec,smul_dotProduct,hz]
    simp
  let u := A⁻¹ *ᵥ b
  have he : A *ᵥ u = b := by
    rw [show A *ᵥ u = (A*A⁻¹) *ᵥ b from mulVec_mulVec _ _ _,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]
  have hs := hr.estimate hc hq hv (t:=1) zero_le_one (u:=u) (by rw [one_smul];exact he)
  rw [mul_one] at hs
  refine ⟨_,hs,?_⟩
  change (A + outer b _).det = A.det * _
  rw [← he,det_outer,smul_dotProduct,smul_eq_mul]
  ring

end Dilute.Route
