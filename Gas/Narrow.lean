module

public import Gas.TagWindow
public import Gas.ZeroTemp

/-!
# Joining diffusion windows with uniform cooling in boxes of bounded side-to-healing-length ratio
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M k : ℕ} {g β h D R ε : ℝ}

/-- Only thermodynamic parameters, before any size or logarithmic restriction. -/
structure Parameters (L N : ℕ) (g β h D : ℝ) : Prop where
  dp : 0 < D
  gp : 0 < g
  gb : g ≤ D
  hp : 0 < h
  scale : h^2 * (g*rho L N) = 1
  time : h^2 ≤ D*β
  cap : rho L N ≤ 2

namespace Parameters
variable (a : Parameters L N g β h D)
include a

theorem cube : h^2*(g*N) = side L^3 := by
  have hh := a.scale
  rw [rho,vol,← mul_div_assoc,← mul_div_assoc,div_eq_iff (pow_pos (side_pos _) 3).ne',
    one_mul] at hh
  exact hh

theorem warm : 0 < β := pos_of_mul_pos_right ((pow_pos a.hp 2).trans_le a.time) a.dp.le

theorem regime {E : ℝ} (he : 4096 ≤ E) (hd : D ≤ E) (hr : R^2 ≤ E) (hc : R^2*D ≤ E)
    (hl : side L/h ≤ R) : Regime L N g β E := by
  have hs := side_pos L
  have hh : side L ^ 2 ≤ R^2 * h^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hs.le ((div_le_iff₀ a.hp).mp hl) _
  refine ⟨he,a.gp.le,a.gb.trans hd,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos a.hp 2)
    rw [a.cube,pow_succ,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) hs.le
  exact hh.trans ((mul_le_mul_of_nonneg_left a.time (sq_nonneg R)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hc a.warm.le))

/-- A small population forces many diffusion times, even if the physical box stays bounded. -/
theorem slow (j : ℕ) (hm : N ≤ M)
    (hh : 1+(j*D)*(j*D*(D*M))^2 ≤ h) : j*side L^2 < β := by
  let c := (j:ℝ)*D
  let A := c*(D*M)
  have hd := a.dp
  have hc : 0 ≤ c := by unfold c;positivity
  have hs := side_pos L
  have ht : c*side L^2 < h^2 := by
    rcases le_or_gt (side L) A with hl|hl
    · have hu : 1 ≤ h := (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg A))).trans hh
      have hx : c*A^2 < h := lt_of_lt_of_le (lt_one_add _) hh
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hl _) hc)
        (hx.trans_le (le_self_pow₀ hu (by decide)))
    have h0 : 0 < g*N := pos_of_mul_pos_right
      (a.cube.symm ▸ pow_pos hs 3 : 0 < h^2*(g*N)) (sq_nonneg _)
    apply lt_of_mul_lt_mul_right _ h0.le
    rw [a.cube,pow_succ _ 2,mul_comm (side L^2),mul_right_comm c]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul a.gb (Nat.cast_le.mpr hm) (Nat.cast_nonneg _) hd.le) hc) hl) (pow_pos hs 2)
  apply lt_of_mul_lt_mul_left _ hd.le
  unfold c at ht
  linarith only [ht,a.time]

end Parameters

theorem narrow_tags (D R : ℝ) (k : ℕ) (hε : 0 < ε) :
    ∃ H : ℝ, ∀ {L N : ℕ} {g β h : ℝ}, Parameters L N g β h D → H ≤ h → side L/h ≤ R →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (law L N g β) e) (equally k) < ε := by
  obtain ⟨c,hc,hw⟩ := window_tags k
  let E := max (max (max 4096 D) (max (R^2) (R^2*D))) (c/ε+1)
  let M := ⌈Real.exp (Real.exp (E^38))⌉₊
  obtain ⟨j,hj⟩ := Winter.bounded D M k hε
  refine ⟨1+(j*D)*(j*D*(D*M))^2,?_⟩
  intro L N g β h a hh hr e
  rcases le_total N M with hn|hn
  · exact hj a.gp.le a.gb hn (a.slow j hn hh) e
  have hh' : max (max 4096 D) (max (R^2) (R^2*D)) ≤ E := le_max_left _ _
  obtain ⟨h1,h2⟩ := max_le_iff.mp hh'
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  have b := a.regime (max_le_iff.mp h1).1 (max_le_iff.mp h1).2 h3 h4 hr
  have hm : Real.exp (Real.exp (E^38)) ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  refine lt_of_le_of_lt (hw b hm a.cap e) ((div_lt_iff₀ b.pos).mpr ?_)
  rw [mul_comm,← div_lt_iff₀ hε]
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)

end Dilute
