module

public import Gas.SoftEstimate
public import Gas.Polar

/-!
# A thermal trace with arbitrary weighted endpoint deletions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D s R r : ℝ} {p : Landscape L}

theorem stamped_take (e : Slots N k) (p : Landscape L) (g t : ℝ) :
    stamped ((takeTags e p)ᵀ * paths L (N-k) g t * takeTags e p) =
      (lowerSoft e p)ᵀ * (bare L (N-k) g t * lowerSoft e p) := by
  let T := lowerSoft e p
  have h : (B L N)ᵀ * (takeTags e p)ᵀ = Tᵀ * (B L (N-k))ᵀ := by
    rw [← transpose_mul,← transpose_mul,lowerSoft_acts]
  rw [stamped,← Matrix.mul_assoc, ← Matrix.mul_assoc,h]
  simp only [Matrix.mul_assoc,← lowerSoft_acts]
  rw [← Matrix.mul_assoc (paths _ _ _ _) (B _ _),show paths L (N-k) g t * B L (N-k) =
     B L (N-k) * bare L (N-k) g t from paths_acts _ _ _ _,
     Matrix.mul_assoc,← Matrix.mul_assoc (B _ _)ᵀ (B _ _),B_isometry, Matrix.one_mul]

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem compress_soft (e : Slots N k) (hp : Soft (g*rho L N) p)
    (hs : 0 < s) (hs' : 2*s ≤ 1/D^2) (hr : (∑ x, p x) ≤ R) (hr0 : 0 < R)
    (hr' : 0 ≤ r) (hb : 2*r ≤ β) :
    (N.choose k : ℝ)*(s/R)^k * (Real.exp (-(r*(k*(D^14*(g*rho L N))))) *
      (bare L N g (β-r) * ((lowerSoft e p)ᵀ * (bare L (N-k) g r * lowerSoft e p))).trace) ≤
        2*(sectorZ L N g β*softBudget L N D s R) := by
  let d := k*(D^14*(g*rho L N))
  let T := lowerSoft e p
  let U := extH (N-k) g (0 : Landscape L)
  let c := (N.choose k : ℝ)*(s/R)^k
  let W := softBudget L N D s R
  have hc : 0 ≤ c := by unfold c;positivity
  have hw : 0 ≤ W := by unfold W softBudget;positivity
  have he : c*(bare L N g β * (Tᵀ*T)).trace ≤ sectorZ L N g β*W := by
    have hm : testAvg (N:=N) g β 0 (exTest p s) ≤ W := by
      simpa using a.soft_all 0 hp hs hs' hr
    apply le_trans (thermal_form_bound T g β (a:=c) (b:=1) (p:=p) (s:=s)
      (fun v => by rw [one_mul]; exact lowerSoft_forward e hp hs.le hr hr0 v))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left hm (sector_pos _ _ _ _).le

  have hf : c*(Real.exp (-(β*d)) * (bare L (N-k) g β * (T*Tᵀ)).trace) ≤ sectorZ L N g β*W := by
    have hz := sector_pos L (N-k) g β
    have hh := thermal_form_bound Tᵀ g β (lowerSoft_reverse e hp hs.le hr hr0)
    rw [transpose_transpose] at hh
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a.soft_all k hp hs hs' hr)
      hz.le) (Real.exp_pos (s*k)).le
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hh.trans h1) (Real.exp_pos (-(β*d))).le).trans
    have hx : Real.exp (s*k) * Real.exp (3*k) ≤ Real.exp (6*k) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right (a.tiny hs') (Nat.cast_nonneg (α:=ℝ) k),
        Nat.cast_nonneg (α:=ℝ) k]
    have hy := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx
      (mul_nonneg (Real.exp_pos (-(β*d))).le hz.le)).trans (a.activity k)) hw
    exact le_trans (le_of_eq (by unfold W;ring)) hy
  have hu : (U + d • 1)ᵀ = U + d • 1 := by
    rw [transpose_add,transpose_smul,transpose_one,show Uᵀ = U from ext_symm _ _ _]
  have ht := slab_interpolate (ext_symm N g (0 : Landscape L)) hu hr' hb T T
  rw [thermal_shift,thermal_shift,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at ht
  change c*(Real.exp (-(r*d))*(bare L N g (β-r) * (Tᵀ * (bare L (N-k) g r * T))).trace)
    ≤ 2*(sectorZ L N g β*W)
  change 2*(Real.exp (-(r*d))*(bare L N g (β-r) * (Tᵀ * (bare L (N-k) g r * T))).trace)
    ≤ (bare L N g β * (Tᵀ*T)).trace + (bare L N g β * (Tᵀ*T)).trace +
       Real.exp (-(β*d)) * (bare L (N-k) g β * (T*Tᵀ)).trace at ht
  linarith only [mul_le_mul_of_nonneg_left ht hc,he,hf,mul_nonneg (sector_pos L N g β).le hw]

end Bulk

end Dilute
