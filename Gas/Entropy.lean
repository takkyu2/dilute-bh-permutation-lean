module

public import Gas.Compare
public import Gas.Mixed

/-!
# Uniform trace bound at any fixed fraction of the diffusion time
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} {g β D C M : ℝ} (e : Slots N k)

theorem free_cap (N : ℕ) (hd : 1 ≤ D) (h : side L^2 ≤ D*β) :
    sectorZ L N 0 β ≤ Real.exp (7/2*D^3) := by
  have hd' := zero_lt_one.trans_le hd
  have hs := side_pos L
  have hb : 0 < β := pos_of_mul_pos_right ((sq_pos_of_pos hs).trans_le h) hd'.le
  have hu : (side L/D)^2 ≤ 8*β/8 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0),div_pow,div_le_iff₀ (by positivity)]
    exact h.trans (by rw [mul_comm];gcongr; exact le_self_pow₀ hd (by norm_num))
  have ht := freeK_eighth L N (by positivity : 0 < 8*β) (div_pos hs hd') hu
  rw [pot,total,thermal_scale,show 8*β*(1/8)=β by ring,← total,← neg_div,
    div_le_div_iff_of_pos_right (by positivity : 0 < 8*β),vol] at ht
  have hv : 7/2 * side L^3/(side L/D)^3 = 7/2 * D^3 := by field_simp
  rw [hv] at ht
  exact (Real.log_le_iff_le_exp (sector_pos _ _ _ _)).mp (neg_le_neg_iff.mp ht)

theorem free_compare (L N : ℕ) (hg : 0 ≤ g) (hb : 0 < β) :
    sectorZ L N g β ≤ sectorZ L N 0 β := by
  have h := pot_comparison (ext_symm N g (0 : Landscape L)) (ext_symm N 0 0) hb
  have he : extH N 0 (0 : Landscape L) - extH N g 0 = -(g • diagonal pairs) := by
    change freeK L N - extH N g 0 = _
    rw [ext_split,show countW (0 : Landscape L) (N := N) = (fun _ => 0) from funext count_zero,
      diagonal_zero,add_zero,sub_add_cancel_left]
  rw [he,mul_neg,Matrix.mul_smul,trace_neg,trace_smul,smul_eq_mul,← testAvg] at h
  have hh : pot (extH N 0 (0 : Landscape L)) β ≤ pot (extH N g (0 : Landscape L)) β := by
    linarith only [h,mul_nonneg hg (testAvg_nonneg N g hb.le (0 : Landscape L) pairs pairs_nonneg)]
  rw [pot,pot,div_le_div_iff_of_pos_right hb,neg_le_neg_iff] at hh
  exact (Real.log_le_log_iff (sector_pos _ _ _ _) (sector_pos _ _ _ _)).mp hh

def traceAllowance (D : ℝ) (k : ℕ) := ((6*D)^3)^k * Real.exp (7/2*D^3)

theorem trace_box (hg : 0 ≤ g) (hd : 1 ≤ D) (h : side L^2 ≤ D*β) :
    tagZ L e g β ≤ traceAllowance D k := by
  have hd' := zero_lt_one.trans_le hd
  have hb : 0 < β := pos_of_mul_pos_right ((sq_pos_of_pos (side_pos L)).trans_le h) hd'.le
  have ht : side L^2/(4*D) ≤ β := (div_le_iff₀ (by positivity)).mpr (by
    linarith only [h,sq_nonneg (side L)])
  exact (tag_drop e hg hb).trans (mul_le_mul (heat_trace _ hd ht)
    ((free_compare L _ hg hb).trans (free_cap _ hd h)) (sector_pos _ _ _ _).le (by positivity))


theorem traceAllowance_nn (hd : 0 ≤ D) (k : ℕ) : 0 ≤ traceAllowance D k := by unfold traceAllowance;positivity

theorem free_zexp (L N : ℕ) (g : ℝ) (hb : 0 < β) :
    Real.exp (β*(-pot (extH N g (0 : Landscape L)) β)) = sectorZ L N g β := by
  rw [pot,neg_div,neg_neg,mul_div_cancel₀ _ hb.ne',Real.exp_log (total_pos (ext_symm _ _ _) _)]
  rfl

theorem Regime.entropic (a : Regime L N g β D) (hm : 1 ≤ M) :
    (1-1/M^2)*(side L^2 * form (tagT L e g (β/2)).col (tagZ L e g β) (pathGen L N g)) ≤
      side L^2 * pot (extH N g (0 : Landscape L)) β + D*traceAllowance (D*M^2) k := by
  have hd := a.pos
  have hm' := zero_lt_one.trans_le hm
  have h1 : 1 ≤ D*M^2 := one_le_mul_of_one_le_of_one_le a.d1 (one_le_pow₀ hm)
  have hp : side L^2 ≤ D*M^2 * (β*(1/M^2)) :=
    a.time.trans_eq (by field_simp)
  have hq := trace_box e a.repulsive h1 hp
  have hf : ((1/M^2) • pathGen L N g)ᵀ = (1/M^2) • pathGen L N g := by
    rw [transpose_smul,pathGen_symm]
  have h := projected_change e hf g β (-pot (extH N g (0 : Landscape L)) β)
  rw [free_zexp L N g a.warm,thermal_scale,← paths,← tagZ,mul_sub,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul] at h
  have hz := sector_pos L N g β
  have ht := tag_pos e L g β
  have hw := traceAllowance_nn (zero_le_one.trans h1) k
  have hx := h.trans (mul_le_mul (inner_lower e L g β) hq (tag_pos _ _ _ _).le ht.le)
  rw [tag_form]
  apply le_of_mul_le_mul_left _ (mul_pos a.warm ht)
  rw [show ∀ t r s : ℝ, β*tagZ L e g β * (t * (r * (s / tagZ L e g β))) =
    β*t*r*s from fun t r s => by field_simp]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (side L)),
    mul_le_mul_of_nonneg_right a.time (mul_nonneg ht.le hw),
    mul_nonneg ht.le (sq_nonneg (side L))]

end Dilute
