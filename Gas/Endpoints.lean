module

public import Gas.EndCost

/-!
# Approximate detailed balance from just the two endpoints
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) {C D g β μ R δ : ℝ} {f : Config L k → ℝ}

def sqT (e : Slots N k) (g β : ℝ) (A : Raw L N) := ipT e g β A A

structure Accuracy (e : Slots N k) (g β C R δ : ℝ) (f : Config L k → ℝ) : Prop where
  c1 : 1 ≤ C
  cr : C ≤ R
  pos : 0 ≤ δ
  unit : sqT e g β (1 : Raw L N) ≤ R
  bound : ∀ U, (f U)^2 ≤ C
  plain : sqT e g β (sym L N - tagFlat L e) ≤ δ^2
  marked : sqT e g β ((sym L N - tagFlat L e) * mark e f) ≤ δ^2

namespace Accuracy

variable {e} (a : Accuracy e g β C R δ f)
include a

theorem r1 : 1 ≤ R := a.c1.trans a.cr

theorem rt : 0 ≤ R := zero_le_one.trans a.r1

theorem balance (hf : Slow β C μ f)
    (h1 : sqT e g β (residual g β μ (mark e f))ᵀ ≤ R)
    (h2 : sqT e g β ((residual g β μ (mark e f))ᵀ * mark e f) ≤ R)
    (hb : 0 ≤ β) :
    |sqT e g β (sym L N * mark e f) -
      weight μ β * sqT e g β (mark e f * sym L N)| ≤ R*δ := by
  let P := sym L N
  let Q := tagFlat L e
  let M := mark e f
  let B := residual g β μ M
  have hz : B * Q = 0 := residual_zero e g hf
  have hs : R ≤ R^2 := by nlinarith [a.r1]
  have hc : bath L e * (M * P)ᵀ = (M * P)ᵀ := by
    rw [transpose_mul,sym_tr,← Matrix.mul_assoc,bath_sym]
  have ht : (M*P)ᵀ = P*M := by rw [transpose_mul,sym_tr,mark_tr]
  have hu := tangent_rev e g β hc (mark_supported e f) μ
  have hl := forward e g β hc (mark_supported e f) μ
  rw [ht,residual_sym] at hu hl
  have h3 : |ipT e g β (B*P)ᵀ (P*M)| ≤ R*δ := by
    have he : ipT e g β (B*P)ᵀ (P*M) = ipT e g β Bᵀ ((P-Q)*M) := by
      rw [ipT,ipT,transpose_transpose,transpose_transpose,← Matrix.mul_assoc B,
        Matrix.mul_sub,hz,sub_zero,Matrix.mul_assoc B P (P*M),
        ← Matrix.mul_assoc P,sym_mul,Matrix.mul_assoc]
    rw [he]
    exact ipT_small e a.rt a.pos (h1.trans hs) a.marked
  have h4 : |ipT e g β (M*P) (B*P)| ≤ R*δ := by
    have he : ipT e g β (M*P) (B*P) = ipT e g β (Bᵀ*M*P) (P-Q) := by
      have he : B * (P-Q) = B * P := by rw [Matrix.mul_sub,hz,sub_zero]
      simp only [ipT,transpose_mul,transpose_transpose,Matrix.mul_assoc,he]
    rw [he]
    exact ipT_small e a.rt a.pos ((ipT_restrict e g β _).trans (h2.trans hs)) a.plain
  have hw : weight μ β ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hf.nn)
  have h5 := mul_le_mul (abs_le.mp h4).2 hw (weight_pos μ β).le (mul_nonneg a.rt a.pos)
  change |ipT e g β (P*M) (P*M) - weight μ β * ipT e g β (M*P) (M*P)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h5,(abs_le.mp h3).1]

end Accuracy

end Dilute
