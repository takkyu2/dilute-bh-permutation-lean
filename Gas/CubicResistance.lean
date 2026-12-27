module

public import Gas.DetEnergy
public import Gas.Green

/-!
# Uniform resistance on every three-dimensional periodic cube
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route



variable {n : ℕ}

def source (y : Site n) : Site n → ℝ :=
  ∑ p, (eig p)⁻¹ • (fun x => wave p (x-y))

theorem source_apply (x y : Site n) :
    source y x = ∑ p, (eig p)⁻¹ * wave p (x-y) := by
  simp only [source,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem source_abs (x y : Site n) : |source y x| ≤ volume n := by
  rw [source_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (p : Site n) : |(eig p)⁻¹ * wave p (x-y)| ≤ (eig p)⁻¹ := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (eig_nn _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (eig_nn _)) (wave_abs _ _)
  exact (sum_le_sum (fun p _ => h p)).trans ((inv_sum n).trans
    (by linarith only [volume_pos n]))

theorem source_lap (x y : Site n) :
    (lap n *ᵥ source y) x = (if x = y then volume n else 0) - 1 := by
  simp only [source,mulVec_sum,mulVec_smul,wave_eigen,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have he (p : Site n) : (eig p)⁻¹ * (eig p * wave p (x-y)) =
      wave p (x-y) - if p = 0 then 1 else 0 := by
    by_cases hp : p = 0
    · simp [hp]
    rw [inv_mul_cancel_left₀ (eig_pos hp).ne',ite_eq_right hp,sub_zero]
  simp only [he,sum_sub_distrib,wave_sum,sub_eq_zero,sum_ite_eq',mem_univ,ite_true]

theorem source_form (y z : Site n) (u : Site n → ℝ) :
    u ⬝ᵥ (lap n *ᵥ (source y - source z)) = volume n * (u y-u z) := by
  rw [mulVec_sub,dotProduct]
  simp only [Pi.sub_apply,source_lap,sub_sub_sub_cancel_right,mul_sub,sum_sub_distrib,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

theorem resistance3 (u : Site n → ℝ) (y z : Site n) :
    (u y - u z)^2 ≤ 4 * ∑ a, ∑ x, (u (x+step n a)-u x)^2 := by
  let s := source y - source z
  let d := u y - u z
  let V := volume n
  have hp := volume_pos n
  have he : s ⬝ᵥ (lap n *ᵥ s) ≤ 4*V^2 := by
    rw [source_form]
    apply le_trans (b:=volume n * (4*volume n)) _ (le_of_eq (by unfold V;ring))
    apply mul_le_mul_of_nonneg_left _ hp.le
    simp only [s,Pi.sub_apply]
    linarith only [(abs_le.mp (source_abs y y)).2,(abs_le.mp (source_abs y z)).1,
      (abs_le.mp (source_abs z y)).1,(abs_le.mp (source_abs z z)).2]
  have h1 : u ⬝ᵥ (lap n *ᵥ s) = V*d := source_form _ _ _
  have h2 : s ⬝ᵥ (lap n *ᵥ u) = V*d := by
    rw [dotProduct_mulVec,← mulVec_transpose,lap_symm,dotProduct_comm]; exact h1
  let x := (4*V) • u - d • s
  have h : 0 ≤ x ⬝ᵥ (lap n *ᵥ x) := by
    rw [lap_form]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [x,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h1,h2] at h
  rw [← lap_form]
  apply le_of_mul_le_mul_left _ (show 0 < V^2 by exact pow_pos hp 2)
  change V^2 * d^2 ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg d)]

end Dilute.Route
