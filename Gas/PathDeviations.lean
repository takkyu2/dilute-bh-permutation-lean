module

public import Gas.PathStat
public import Gas.Typical
public import Gas.Moment

/-!
# Small and bounded one-path observables give extensive upper tails
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

abbrev Path := DoubleFilm z.L z.n
abbrev freeCost (c : Site z.L) := feeMean z.S z.h c

theorem free_mono (c : Site z.L) : Monotone (z.freeCost c) := feeMean_mono _ _ _

variable {s K ε : ℝ}

theorem exp_rate (_hd : 0 < D) (hs : 0 < s) (hs' : 2*s ≤ 1/D^2) (_hk : 0 < K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r M : ℝ} (hr : s*wingExponent D+2*b ≤ a*r)
    (he : a*M*Real.exp (a*K) ≤ s/wingPrice D) :
    ∀ᶠ z in experiments D, ∀ (c : Site z.L) (f : z.Path → ℝ),
      (∀ w, 0 ≤ f w) → (∀ w, f w ≤ K) → z.freeCost c f ≤ M*z.h^3 →
      z.good b (fun w => (∑ i, f (w i)) ≤ r*z.loadB) := by
  filter_upwards [moment hs hs',small_prefactor hb (D:=D)] with z hz hv
  intro c f hf hu hm
  have hf' (i) : 0 ≤ a*f i := mul_nonneg ha.le (hf i)
  have h1 := hz c (fun w => a*f w) hf' (by
    rw [← feeMean_apply]
    have hc : ∀ w, Real.exp (a*f w)-1 ≤ a*f w*Real.exp (a*K) :=
      fun w => exp_linear (hf' w) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu w) ha.le))
    apply le_trans (z.free_mono c hc)
    rw [Stat.times,Stat.scale]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha.le)
      (Real.exp_pos _).le)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right he (pow_nonneg z.a.hp.le 3)))
  apply good_exp (a:=s*wingExponent D) h1 _ hv
  intro w h
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_right hr z.Jpos.le).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le)

theorem small_test (hd : 0 < D) (hε : 0 < ε) :
    ∃ M > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ z in experiments D,
      ∀ (c : Site z.L) (f : z.Path → ℝ), (∀ w, 0 ≤ f w) → (∀ w, f w ≤ 1) →
        z.freeCost c f ≤ M*z.h^3 → z.good b (fun w => (∑ i, f (w i)) ≤ ε*z.loadB) := by
  have hx : 0 < wingExponent D := by unfold wingExponent;positivity
  let s := min ((1/D^2)/2) ((ε/2)/wingExponent D)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs' : 2*s ≤ 1/D^2 := by linarith only [show s ≤ 1/D^2/2 from min_le_left _ _]
  have hp := wingPrice_pos hd
  have hm := (le_div_iff₀ hx).mp (show s ≤ ε/2/wingExponent D from min_le_right _ _)
  refine ⟨s/wingPrice D/Real.exp 1,by positivity,ε/4,by positivity,
    exp_rate hd hs hs' zero_lt_one zero_lt_one (by positivity) (by linarith only [hm]) ?_⟩
  rw [one_mul,one_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem bounded_test (hd : 0 < D) (hk : 0 < K) {M : ℝ} (hm : 0 < M) :
    ∃ r > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ z in experiments D,
      ∀ (c : Site z.L) (f : z.Path → ℝ), (∀ w, 0 ≤ f w) → (∀ w, f w ≤ K) →
        z.freeCost c f ≤ M*z.h^3 → z.good b (fun w => (∑ i, f (w i)) ≤ r*z.loadB) := by
  let s := 1/D^2/2
  have hp := wingPrice_pos hd
  have hs : 0 < s := by unfold s;positivity
  let a := min (1/K) (s/wingPrice D/(M*Real.exp 1))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hx : 0 < wingExponent D := by unfold wingExponent;positivity
  have he := (le_div_iff₀ hk).mp (show a ≤ 1/K from min_le_left _ _)
  have h2 := (le_div_iff₀ (show 0 < M*Real.exp 1 by positivity)).mp
    (show a ≤ s/wingPrice D/(M*Real.exp 1) from min_le_right _ _)
  refine ⟨(s*wingExponent D+2)/a,by positivity,1,zero_lt_one,
    exp_rate hd hs (by unfold s;linarith) hk ha zero_lt_one (by field_simp;norm_num) ?_⟩
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg ha.le hm.le)).trans
  rw [mul_assoc]; exact h2

end Trial

end Dilute
