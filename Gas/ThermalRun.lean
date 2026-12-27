module

public import Gas.K10

/-!
# Continuous approach to the zero-temperature endpoint
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute



def DiffusiveAt (L N : ℕ → ℕ) (g T : ℕ → ℝ) : Prop :=
  Tendsto L atTop atTop ∧ Tendsto N atTop atTop ∧
  ∃ G A C : ℝ, ∀ᶠ n in atTop,
    0 ≤ g n ∧ g n ≤ G ∧ g n * N n / side (L n) ≤ A ∧
    (N n:ℝ) / side (L n)^3 ≤ ((2:ℕ):ℝ) ∧ 0 ≤ T n ∧ T n * side (L n)^2 ≤ C

namespace DiffusiveAt

/-- A positive-temperature representative. At a zero entry use a finite
inverse temperature whose ratio to the diffusion time goes to infinity. -/
def approxRun (L N : ℕ → ℕ) (g T : ℕ → ℝ) : Run :=
  ⟨L,N,g,fun n => if T n = 0 then ((n:ℝ)+1)*side (L n)^2 else (T n)⁻¹⟩

variable {L N : ℕ → ℕ} {g T : ℕ → ℝ}

theorem ratio (L N : ℕ → ℕ) (g T : ℕ → ℝ) (n : ℕ) :
    ((approxRun L N g T).ratio n)⁻¹ =
      if T n = 0 then 1/((n:ℝ)+1) else T n * side (L n)^2 := by
  simp only [Run.ratio,approxRun]
  have hs := side_pos (L n)
  split
  · rw [mul_div_cancel_right₀ _ (by positivity),one_div]
  rw [inv_div,div_inv_eq_mul,mul_comm]

theorem positive (n : ℕ) (ht : 0 ≤ T n) :
    0 < ((approxRun L N g T).ratio n)⁻¹ := by
  rw [ratio]
  split
  · positivity
  next hn => exact mul_pos (lt_of_le_of_ne ht (Ne.symm hn)) (pow_pos (side_pos _) _)

theorem regular (a : DiffusiveAt L N g T) : Diffusive (approxRun L N g T) := by
  obtain ⟨hl,hn,G,A,C,h⟩ := a
  have hm : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨hl,hn,G,A,(max 1 C)⁻¹,inv_pos.mpr hm,?_⟩
  filter_upwards [h] with n hs
  obtain ⟨hg,hg',ha,hr,ht,hc⟩ := hs
  refine ⟨hg,hg',ha,hr,?_⟩
  apply (inv_le_comm₀ hm (inv_pos.mp (positive n ht))).mpr
  rw [ratio]
  split
  · exact (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans (le_max_left _ _)
  exact hc.trans (le_max_right _ _)

theorem supports (a : DiffusiveAt L N g T) :
    ∀ᶠ n in atTop, 0 ≤ g n ∧ 0 ≤ T n := by
  obtain ⟨_,_,_,_,_,h⟩ := a
  exact h.mono fun _ hn => ⟨hn.1,hn.2.2.2.2.1⟩

theorem scaling (a : DiffusiveAt L N g T) {c : ℝ}
    (h : Tendsto (fun n => T n * side (L n)^2) atTop (𝓝 c)) :
    AsRatio (approxRun L N g T) (if c = 0 then none else some c⁻¹) := by
  let r := approxRun L N g T
  have hp : ∀ᶠ n in atTop, 0 < (r.ratio n)⁻¹ := a.supports.mono fun n hn => positive n hn.2
  have ht : Tendsto (fun n => (r.ratio n)⁻¹) atTop (𝓝 c) := by
    apply h.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq,ratio]
    split
    next hn => rw [hn,zero_mul,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    rw [sub_self,abs_zero];positivity
  have hc := ge_of_tendsto ht (hp.mono fun _ hn => hn.le)
  split
  next he =>
    subst c
    have hu : Tendsto (fun n => (r.ratio n)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,hp⟩
    change Tendsto r.ratio atTop atTop
    exact (tendsto_inv_nhdsGT_zero.comp hu).congr fun _ => inv_inv _
  next he =>
    exact ⟨inv_pos.mpr (lt_of_le_of_ne hc (Ne.symm he)),
      (ht.inv₀ he).congr fun _ => inv_inv _⟩

end DiffusiveAt

end Dilute
