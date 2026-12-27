module

public import Gas.Continuum
public import Gas.CountBag

/-!
# Thermodynamic sequences and both regimes of the diffusion ratio
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Run where
  L : ℕ → ℕ
  N : ℕ → ℕ
  g : ℕ → ℝ
  β : ℕ → ℝ

def Run.distribution (r : Run) (n : ℕ) := law (r.L n) (r.N n) (r.g n) (r.β n)
def Run.ratio (r : Run) (n : ℕ) := r.β n / side (r.L n)^2
def Run.free (r : Run) : Run := {r with g := fun _ => 0}
def Run.take (r : Run) (u : ℕ → ℕ) : Run := ⟨r.L ∘ u,r.N ∘ u,r.g ∘ u,r.β ∘ u⟩
def Run.F (r : Run) (n : ℕ) := density (r.distribution n)

structure Dilution (r : Run) (D : ℝ) : Prop where
  size : Tendsto r.L atTop atTop
  number : Tendsto r.N atTop atTop
  scale : ∀ᶠ n in atTop, Regime (r.L n) (r.N n) (r.g n) (r.β n) D
  population : ∀ᶠ n in atTop, rho (r.L n) (r.N n) ≤ 2

def AsRatio (r : Run) : Option ℝ → Prop
  | some b => 0 < b ∧ Tendsto r.ratio atTop (𝓝 b)
  | none => Tendsto r.ratio atTop atTop

def modeLimit (b : Option ℝ) (j : ℕ) : ℝ :=
  match b with
  | some t => theta (j*t)
  | none => 1

def intensityAt (b : Option ℝ) (j : ℕ) : ℝ := modeLimit b j / j

variable {D : ℝ} {r : Run} {b : Option ℝ} {t : ℝ}

theorem AsRatio.positive (h : AsRatio r b) (j : ℕ) (hj : 0 < j) : 0 < intensityAt b j := by
  apply div_pos _ (Nat.cast_pos.mpr hj)
  cases b with
  | none => exact zero_lt_one
  | some t => exact theta_pos (mul_pos (Nat.cast_pos.mpr hj) h.1)

namespace Dilution
variable (a : Dilution r D)
include a

theorem big : 4096 ≤ D := by obtain ⟨n,hn⟩ := a.scale.exists;exact hn.big
theorem pos : 0 < D := by linarith [a.big]

theorem ideal : Dilution r.free D :=
  ⟨a.size,a.number,a.scale.mono (fun _ h => h.ideal),a.population⟩

theorem larger {T : ℝ} (hd : D ≤ T) : Dilution r T :=
  ⟨a.size,a.number,a.scale.mono (fun _ h => h.enlarge hd),a.population⟩

theorem subseq {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) : Dilution (r.take u) D :=
  ⟨a.size.comp hu,a.number.comp hu,hu.eventually a.scale,hu.eventually a.population⟩

theorem side_limit : Tendsto (fun n => side (r.L n)) atTop atTop := side_infty a.size

theorem n_limit : Tendsto (fun n => (r.N n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp a.number

theorem central : ∀ᶠ n in atTop, Central (r.distribution n) :=
  a.scale.mono fun _ h => mass_central_law h
where
  mass_central_law {n} (h : Regime (r.L n) (r.N n) (r.g n) (r.β n) D) :
      Central (r.distribution n) :=
    fun _ _ hc => congrArg (· / totalMass (r.L n) (r.N n) (r.g n) (r.β n))
      (mass_central _ _ h.repulsive h.warm hc)

theorem norm : ∀ᶠ n in atTop, E (r.N n) (r.F n) = 1 :=
  a.central.mono fun _ h => h.total.trans (law_sum _ _ _ _)

theorem nn : ∀ᶠ n in atTop, ∀ M, 0 ≤ r.F n M :=
  a.scale.mono fun _ h => density_nn (law_nn h.repulsive h.warm.le)

theorem finite_trace (h : AsRatio r (some t)) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => traceOne (r.L n) (j*r.β n)) atTop (𝓝 (theta (j*t))) := by
  apply trace_limit a.size _ (mul_pos (Nat.cast_pos.mpr hj) h.1)
  simpa only [Run.ratio,← mul_div_assoc] using h.2.const_mul (j:ℝ)

end Dilution

end Dilute
