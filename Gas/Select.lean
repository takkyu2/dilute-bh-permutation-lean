module

public import Gas.Brush

/-!
# Selecting the largest admissible set by testing only its exterior
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush
variable (p : Brush D) (z : Trial D)

variable (c : z.Point → z.Point) (w : z.Paths) (u : Fin z.N → Bool)

def active (i : Fin z.N) := p.loose (z:=z) w i ∧ u i = true
def isolated (i : Fin z.N) :=
  p.active z w u i ∧ ∀ j, p.active z w u j → i ≠ j → ∀ b,
    z.spacing p.Q < separation (z.tips b w i) (z.tips b w j)
def aligned (i : Fin z.N) :=
  ∀ b, separation (c (z.S.start w i)) (z.tips b w i) ≤ p.R*z.h
def testFee (i : Fin z.N) (I : Finset (Fin z.N)) :=
  ∀ b, z.externalPrice b (z.tips b w i) w Iᶜ ≤ p.M
def permitted (i : Fin z.N) (I : Finset (Fin z.N)) :=
  p.isolated z w u i ∧ p.aligned z c w i ∧ z.motion (w i) ≤ p.H*z.h ∧ p.testFee z w i I

def fits (I : Finset (Fin z.N)) := ∀ i ∈ I, p.permitted z c w u i I
def selected : Finset (Fin z.N) := univ.filter fun i => ∃ I, i ∈ I ∧ p.fits z c w u I

def usable (i : Fin z.N) :=
  p.loose (z:=z) w i ∧ p.aligned z c w i ∧ z.motion (w i) ≤ p.H*z.h ∧
    ∀ b, z.externalPrice b (z.tips b w i) w univ ≤ p.M

theorem maximal {I} (h : p.fits z c w u I) : I ⊆ p.selected z c w u :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,I,hi,h⟩

theorem accepted : p.fits z c w u (p.selected z c w u) := by
  intro i hi
  obtain ⟨I,hj,he⟩ := (mem_filter.mp hi).2
  obtain ⟨h1,h2,h3,h4⟩ := he i hj
  exact ⟨h1,h2,h3,fun b => (z.price_increasing b _ w
    (compl_le_compl (p.maximal z c w u he))).trans (h4 b)⟩

theorem picks {i} (hi : p.usable z c w i) (hu : solo (p.neighbors (z:=z) w) u i) :
    i ∈ p.selected z c w u := by
  have h1 : u i = true := by simpa [bit] using hu i (p.near_self (z:=z) w hi.1)
  have h2 : p.isolated z w u i := by
    refine ⟨⟨hi.1,h1⟩,?_⟩
    intro j hj ne b
    by_contra! h
    have hv := hu j (mem_filter.mpr ⟨(p.in_pool (z:=z) w j).mpr hj.1,b,h⟩)
    simp [bit,ne.symm,hj.2] at hv
  have he : p.fits z c w u {i} := by
    intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨h2,hi.2.1,hi.2.2.1,fun b => (z.price_increasing b _ w
      (subset_univ _)).trans (hi.2.2.2 b)⟩
  exact p.maximal z c w u he (mem_singleton_self _)

theorem separated (b : Bool) :
    Spaced (p.selected z c w u) (z.tips b w) (z.spacing p.Q) := fun i hi j hj ne =>
  (p.accepted z c w u i hi).1.2 j (p.accepted z c w u j hj).1.1 ne b

theorem close {i} (hi : i ∈ p.selected z c w u) :
    separation (z.S.start w i) (z.S.finish w i) ≤ 2*p.R*z.h := by
  have hh := (p.accepted z c w u i hi).2.1
  apply le_trans (sep_triangle _ (c (z.S.start w i)) _)
  rw [sep_symm]
  exact (add_le_add (hh false) (hh true)).trans_eq (by ring)

end Brush

end Dilute
