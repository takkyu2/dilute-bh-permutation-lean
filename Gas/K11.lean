module

public import Gas.SampleTest

/-!
# Macroscopic ranked cycles in the full logarithmic window, in the ℓ¹ topology
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {N : ℕ}

open MeasureTheory

def rankedLaw (p : Perm N → ℝ) := mixture p (fun π _ => fractions N (profile π))
def rankedPD := mixture (fun _ : Unit => (1:ℝ)) (fun _ => pd)

theorem ranked_integral {p : Perm N → ℝ} (hp : ∀ π, 0 ≤ p π) (hs : ∑ π, p π = 1)
    {f : Masses → ℝ} (hf : Measurable f) (hi : Integrable f (rankedLaw p)) :
    ∫ x, f x ∂(rankedLaw p : Measure Masses) =
      ∑ π, p π * f (fractions N (profile π)) := by
  have h : HasSum p 1 := hs ▸ hasSum_fintype p
  have hu := mixture_integral hp h (Y:=fun π _ => fractions N (profile π))
    (fun _ => measurable_const) hf hi
  simpa [rankedLaw] using hu.tsum_eq.symm

theorem pd_integral {f : Masses → ℝ} (hf : Measurable f) (hi : Integrable f rankedPD) :
    ∫ x, f x ∂(rankedPD : Measure Masses) = PDmean f := by
  have h : HasSum (fun _ : Unit => (1:ℝ)) 1 := by
    simp
  have hu := mixture_integral (fun _ => zero_le_one) h (Y:=fun _ => pd)
    (fun _ => pd_measurable) hf hi
  simpa [rankedPD,PDmean] using hu.tsum_eq.symm

theorem Mesoscopic.probability {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h) :
    ∀ᶠ n in atTop, let p := lawAt (L n) (N n) (g n) (T n); (∀ π, 0 ≤ p π) ∧ (∑ π, p π) = 1 ∧ Central p := by
  obtain ⟨G,Θ,hw⟩ := a.2.2
  filter_upwards [hw] with n h
  exact lawAt_probability _ _ h.1.le h.2.2.2.2.2.2.1

variable {ns : ℕ → ℕ} {p : ∀ n, Perm (ns n) → ℝ}

def CentralSequence (p : ∀ n, Perm (ns n) → ℝ) : Prop :=
  ∀ᶠ n in atTop, (∀ π, 0 ≤ p n π) ∧ (∑ π, p n π) = 1 ∧ Central (p n)

def UniformSamples (p : ∀ n, Perm (ns n) → ℝ) : Prop :=
  ∀ (k : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ e : Fin k ↪ Fin (ns n),
    tv (deletedLaw (p n) e) (equally k) < ε

theorem UniformSamples.ranked (a : UniformSamples p) (b : CentralSequence p)
    (hn : Tendsto ns atTop atTop) :
    Tendsto (fun n => rankedLaw (p n)) atTop (𝓝 rankedPD) := by
  apply unit_criterion
  intro f C hc hg hC hl
  have hf : UnitTest f C := ⟨hC,fun x => (hg x).1,fun x => (hg x).2,hl⟩
  rw [pd_integral hc.measurable (int_unit hc hg _)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,_,δ,hd,ht⟩ := Sample.choose_sample hf he
  filter_upwards [b,hn.eventually (eventually_ge_atTop k),a k hd] with n hp hs he
  obtain ⟨hp,h1,hc'⟩ := hp
  rw [ranked_integral hp h1 hc.measurable (int_unit hc hg _)]
  exact ht ⟨_,hp,h1⟩ hc' hs he

theorem UniformSamples.PD (a : UniformSamples p) (b : CentralSequence p)
    (hn : Tendsto ns atTop atTop) (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n => ∑ π, p n π * f (fractions (ns n) (profile π)))
      atTop (𝓝 (PDmean f)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (a.ranked b hn) f
  rw [pd_integral f.continuous.measurable (f.integrable _)] at ht
  apply ht.congr'
  filter_upwards [b] with n hp
  exact ranked_integral hp.1 hp.2.1 f.continuous.measurable (f.integrable _)

theorem Mesoscopic.PD {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    (hn : Tendsto N atTop atTop) (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n => ∑ π, lawAt (L n) (N n) (g n) (T n) π * f (fractions (N n) (profile π)))
      atTop (𝓝 (PDmean f)) := by
  exact UniformSamples.PD (p:=fun n => lawAt (L n) (N n) (g n) (T n)) (fun k {_} he => a.tags k he)
    a.probability hn f

end Dilute
