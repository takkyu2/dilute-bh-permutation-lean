module

public import Gas.K11

/-!
# A power-law sequence outside the growing diffusion windows
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute



def powerRun : Run := ⟨id,fun n => (n+3)^2,fun _ => 1,side⟩

theorem power_count (n : ℕ) : (powerRun.N n:ℝ) = side n^2 := by simp [powerRun,side]

theorem power_density (n : ℕ) :
    (powerRun.N n:ℝ) / side (powerRun.L n)^3 = (side n)⁻¹ := by
  have hs := side_pos n
  change (powerRun.N n:ℝ) / side n^3 = _
  rw [power_count]
  field_simp

theorem power_window (n : ℕ) :
    InWindow (powerRun.L n) (powerRun.N n) (powerRun.g n) (side n)⁻¹ (Real.sqrt (side n)) 1 1 := by
  have hs := side_pos n
  have hh : 1 ≤ side n := by unfold side;linarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [InWindow,power_density,show powerRun.g n = 1 from rfl,one_mul,
    Real.sq_sqrt hs.le,mul_inv_cancel₀ hs.ne']
  exact ⟨zero_lt_one,le_rfl,inv_pos.mpr hs,(inv_le_one_of_one_le₀ hh).trans one_le_two,
    Real.sqrt_pos_of_pos hs,trivial,(inv_pos.mpr hs).le,le_rfl⟩

theorem power_result :
    Mesoscopic powerRun.L powerRun.N powerRun.g (fun n => (side n)⁻¹) (fun n => Real.sqrt (side n)) ∧
    Tendsto powerRun.N atTop atTop ∧ Tendsto powerRun.ratio atTop (𝓝 0) ∧
    ¬∃ d, Growing powerRun d := by
  have ht : Tendsto side atTop atTop := side_infty tendsto_id
  refine ⟨⟨Real.tendsto_sqrt_atTop.comp ht,?_,1,1,Eventually.of_forall power_window⟩,?_,?_,?_⟩
  · have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    apply (hh.comp ht).congr
    intro n
    rw [power_density,Function.comp_apply,← Real.sqrt_eq_rpow,pow_succ _ 2,
      Real.sq_sqrt (side_pos n).le,inv_mul_cancel_left₀ (side_pos n).ne']
    rfl
  · apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ (n+3)^2
    exact (Nat.le_add_right n 3).trans (Nat.le_self_pow (by decide) _)
  · apply ht.inv_tendsto_atTop.congr
    intro n
    change (side n)⁻¹ = side n / side n^2
    have hs := side_pos n
    field_simp
  rintro ⟨d,hd⟩
  obtain ⟨n,hn⟩ := hd.2.exists
  obtain ⟨_,_,ha,_,_,hb⟩ := hn
  have hs := side_pos n
  change 1*(powerRun.N n:ℝ)/side n ≤ d n at ha
  rw [power_count,one_mul,sq,mul_div_cancel_right₀ _ hs.ne'] at ha
  rw [power_count] at hb
  have h1 : 1 ≤ side n := by unfold side;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh := (pow_le_pow_left₀ hs.le ha 2).trans
    (pow_le_pow_right₀ (h1.trans ha) (by decide : 2 ≤ 38))
  linarith only [hh,hb,Real.add_one_le_exp (d n^38),Real.add_one_le_exp (Real.exp (d n^38))]

end Dilute
