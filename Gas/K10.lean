module

public import Gas.Temperature

/-!
# Uniform laws of fixed samples throughout the logarithmic dilute window
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute



def InWindow (L N : ℕ) (g T h G Θ : ℝ) : Prop :=
  let ρ := (N:ℝ) / side L^3
  0 < g ∧ g ≤ G ∧ 0 < ρ ∧ ρ ≤ ((2:ℕ):ℝ) ∧ 0 < h ∧ h^2 * (g*ρ) = 1 ∧ 0 ≤ T ∧ T ≤ Θ*(g*ρ)

def Mesoscopic (L N : ℕ → ℕ) (g T h : ℕ → ℝ) : Prop :=
  Tendsto h atTop atTop ∧
  Tendsto (fun n => Real.log (side (L n)) / ((N n:ℝ) / side (L n)^3 * h n^3)) atTop (𝓝 0) ∧
  ∃ G Θ : ℝ, ∀ᶠ n in atTop, InWindow (L n) (N n) (g n) (T n) (h n) G Θ

theorem finite_window (G Θ : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ {L N : ℕ} {g T h : ℝ}, InWindow L N g T h G Θ →
      H ≤ h → Real.log (side L) ≤ c*((N:ℝ)/side L^3 * h^3) →
      ∀ e : Fin k ↪ Fin N, tv (deletedLaw (lawAt L N g T) e) (equally k) < ε := by
  let D := max 1000000 (max G Θ)
  have hd : 1000000 ≤ D := le_max_left _ _
  have dp : 0 < D := by linarith
  obtain ⟨h1,h2⟩ := max_le_iff.mp (show max G Θ ≤ D from le_max_right _ _)
  obtain ⟨H,c,hc,hb⟩ := two_thresholds hd k hε
  refine ⟨max 1 H,zero_lt_one.trans_le (le_max_left _ _),c,hc,?_⟩
  intro L N g T h a hh hl e
  obtain ⟨hg,hG,hr,hu,hp,hs,ht,hT⟩ := a
  rcases ht.eq_or_lt with he|he
  · rw [← he,(at_zero L N hg.le).2,equally_delete];exact hε
  rw [lawAt,ite_eq_right he.ne']
  have ht' : h^2 ≤ D*T⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ he]
    exact (mul_le_mul_of_nonneg_left hT (sq_nonneg h)).trans
      (by rw [mul_left_comm,hs,mul_one];exact h2)
  have b : Parameters L N g T⁻¹ h D := ⟨dp,hg,hG.trans h1,hp,by rw [rho,vol];exact hs,
    ht',by rw [rho,vol];exact hu⟩
  exact hb b (max_le_iff.mp hh).2 (by rw [cellMass,rho,vol];exact hl) e

theorem Mesoscopic.tags {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (N n),
      tv (deletedLaw (lawAt (L n) (N n) (g n) (T n)) e) (equally k) < ε := by
  obtain ⟨hh,hl,G,Θ,hw⟩ := a
  obtain ⟨H,_,c,hc,hb⟩ := finite_window G Θ k hε
  filter_upwards [hh.eventually (eventually_ge_atTop H),hw,
    hl.eventually (eventually_lt_nhds hc)] with n hn ha hr
  apply hb ha hn
  exact (div_lt_iff₀ (mul_pos ha.2.2.1 (pow_pos ha.2.2.2.2.1 3))).mp hr |>.le

end Dilute
