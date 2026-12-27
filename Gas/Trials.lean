module

public import Gas.WingBound

/-!
# Order of limits for the long-box regime
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Seed (D : ℝ) where
  L : ℕ
  N : ℕ
  g : ℝ
  β : ℝ
  h : ℝ
  a : Bulk L N g β h D
  density : rho L N ≤ 2

structure Trial (D : ℝ) extends Seed D where
  n : ℕ

namespace Seed
variable {D : ℝ}

def loadB (z : Seed D) := cellMass z.L z.N z.h

def asymptotic (D : ℝ) : Filter (Seed D) :=
  (comap (fun z => z.h) atTop ⊓ comap (fun z => side z.L/z.h) atTop) ⊓
  comap (fun z => Real.log (side z.L)/z.loadB) (𝓝 0)

theorem h_grows (D : ℝ) : Tendsto (fun z => z.h) (asymptotic D) atTop :=
  tendsto_comap.mono_left ((inf_le_left.trans inf_le_left))

theorem box_grows (D : ℝ) : Tendsto (fun z => side z.L/z.h) (asymptotic D) atTop :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

theorem logarithm (D : ℝ) :
    Tendsto (fun z => Real.log (side z.L)/z.loadB) (asymptotic D) (𝓝 0) :=
  tendsto_comap.mono_left inf_le_right

theorem load_grows (D : ℝ) : Tendsto loadB (asymptotic D) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(h_grows D).eventually (eventually_ge_atTop (D*b))] with z hz
  apply le_of_mul_le_mul_left _ z.a.d0
  exact hz.trans (z.a.b_id.symm.le.trans
    (mul_le_mul_of_nonneg_right z.a.bounded z.a.bpos.le))

end Seed

def experiments (D : ℝ) : Filter (Trial D) := Filter.map (fun x => Trial.mk x.1 x.2)
  ((Seed.asymptotic D).curry atTop)

namespace Trial
variable {D : ℝ}

theorem eventually {p : Trial D → Prop} : (∀ᶠ z in experiments D, p z) ↔
    ∀ᶠ u in Seed.asymptotic D, ∀ᶠ n in atTop, p ⟨u,n⟩ :=
  eventually_map.trans eventually_curry_iff

theorem fine {p : Trial D → Prop} (h : ∀ u : Seed D, ∀ᶠ n in atTop, p ⟨u,n⟩) :
    ∀ᶠ z in experiments D, p z := eventually.mpr (Eventually.of_forall h)

theorem seed (D : ℝ) : Tendsto toSeed (experiments D) (Seed.asymptotic D) := by
  intro s hs
  exact eventually.mpr (show ∀ᶠ u in Seed.asymptotic D, ∀ᶠ _n : ℕ in atTop, u ∈ s from
    (show ∀ᶠ u in Seed.asymptotic D, u ∈ s from hs).mono fun _ hu => Eventually.of_forall fun _ => hu)

theorem h_grows (D : ℝ) : Tendsto (fun z => z.h) (experiments D) atTop :=
  (Seed.h_grows D).comp (seed D)

theorem box_grows (D : ℝ) : Tendsto (fun z => side z.L/z.h) (experiments D) atTop :=
  (Seed.box_grows D).comp (seed D)

theorem logarithm (D : ℝ) :
    Tendsto (fun z => Real.log (side z.L)/z.loadB) (experiments D) (𝓝 0) :=
  (Seed.logarithm D).comp (seed D)

theorem load_grows (D : ℝ) : Tendsto (fun z => z.loadB) (experiments D) atTop :=
  (Seed.load_grows D).comp (seed D)

variable (z : Trial D)

abbrev Paths := Family (DoubleFilm z.L z.n) z.N
abbrev X := Config z.L z.N
abbrev S := wing z.L z.a.coupling.le z.h D z.n
abbrev gap := gapKernel z.L z.N z.g z.β z.h D
abbrev Z := totalMass z.L z.N z.g z.β
abbrev expectation := wingCut z.S z.gap
abbrev dt := tickSpan z.h D / z.n

theorem Jpos : 0 < z.loadB := z.a.bpos
theorem Zpos : 0 < z.Z := norm_pos _ _ _ _
theorem green : ∀ X Y, 0 ≤ (outsideW z.S z.gap * z.S.matrix z.N) X Y :=
  raw_product_nn (raw_product_nn (raw_product_nn (z.S.matrix_nn) z.a.gap_nn) z.S.matrix_nn)
    z.S.matrix_nn

theorem mono {f k : z.Paths → ℝ} (hf : ∀ w, f w ≤ k w) :
    z.expectation f ≤ z.expectation k := cut_mono _ _ z.green hf

theorem moment {s : ℝ} (hs : 0 < s) (hs' : 2*s ≤ 1/D^2) :
    ∀ᶠ z in experiments D, ∀ (c : Site z.L) (f : DoubleFilm z.L z.n → ℝ), (∀ i, 0 ≤ f i) →
      feeMass z.h c (z.S.single (fun i => Real.exp (f i)-1)) ≤ s/wingPrice D*z.h^3 →
      z.expectation (fun w => Real.exp (∑ i, f (w i))) ≤
        6*((z.N:ℝ)+1)*z.Z * Real.exp (s*wingExponent D*z.loadB) :=
  fine fun u => u.a.wing_test hs hs'

theorem mesh_fine (D : ℝ) : ∀ᶠ z in experiments D, 0 < z.n ∧ z.dt ≤ 1/4 := by
  apply fine
  intro u
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4*tickSpan u.h D))]
    with n hn he
  exact ⟨hn, (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mpr (by linarith only [he])⟩

end Trial

end Dilute
