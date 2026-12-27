module

public import Gas.DoublePeak
public import Gas.PeakBound
public import Gas.Sew

/-!
# Placing the marked slots on the two layers of a periodic graph
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {N k n : ℕ} {m d : ℝ}
open Sum

structure Painting (N n : ℕ) where
  T : Finset (Fin N)
  U : Finset (Fin N)
  x : Fin N → Site n
  y : Fin N → Site n

namespace Painting

abbrev Slots (N : ℕ) := Fin N ⊕ Fin N
abbrev Shade (N n : ℕ) := Site n ⊕ Fin N
abbrev Vertices (N n : ℕ) := Shade N n ⊕ Shade N n

def ink (T : Finset (Fin N)) (x : Fin N → Site n) (i : Fin N) : Shade N n :=
  if i ∈ T then inl (x i) else inr i

def Clear (T : Finset (Fin N)) (x : Fin N → Site n) (σ : Perm N) :=
  ∀ i, ink T x (σ i) = ink T x i

variable {T U : Finset (Fin N)} {x y : Fin N → Site n} {σ τ : Perm N}

theorem ink_iff (T : Finset (Fin N)) (x : Fin N → Site n) (i z) :
    ink T x i = inl z ↔ i ∈ T ∧ x i = z := by
  by_cases hi : i ∈ T <;> simp [ink,hi]

theorem Clear.within (h : Clear T x σ) : Within σ T := by
  intro i hi
  specialize h i
  by_cases hv : σ i ∈ T <;> simp [ink,hi,hv] at h
  exact h

theorem Clear.label (h : Clear T x σ) (i) : x (σ i) = x i := by
  by_cases hi : i ∈ T
  · exact ((ink_iff _ _ _ _).mp ((h i).trans ((ink_iff _ _ _ _).mpr ⟨hi,rfl⟩))).2
  rw [h.within _ hi]

theorem clear_swap {i j} (h : ink T x i = ink T x j) : Clear T x (Equiv.swap i j) := by
  intro l
  rw [Equiv.swap_apply_def]
  split_ifs <;> grind

variable (p : Painting N n)
def grid : Grid (Slots N) (Vertices N n) n where
  c := Sum.map (ink p.T p.x) (ink p.U p.y)
  A z := inl (inl z)
  B z := inr (inl z)
  ai := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  bi := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  sep := by simp

def outside := univ.filter fun i => ink p.T p.x i ≠ inl 0

theorem face (h : Clear p.T p.x σ) : Face σ p.outside p.grid.rest := by
  constructor
  · intro i
    simp [Grid.in_rest,outside,grid,h i]
  intro i
  simp [Grid.in_rest,grid]

theorem B_marks : ∀ i ∈ p.U, inr i ∈ p.grid.marked := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,p.y i,?_⟩
  simp [grid,ink,hi]

def group := univ.filter (Clear p.T p.x)
theorem member : σ ∈ p.group ↔ Clear p.T p.x σ := by simp [group]
theorem ident : 1 ∈ p.group := p.member.mpr fun _ => rfl

def graphWeight (f : Perm N → ℝ) (ρ : Equiv.Perm (Slots N)) :=
  ∑ σ ∈ p.group, ∑ τ, f τ * flag (ρ = double σ τ)

theorem graph_nn {f : Perm N → ℝ} (hf : ∀ π, 0 ≤ f π) (ρ) : 0 ≤ p.graphWeight f ρ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hf _) (flag_nn _)

theorem graph_eq (f : Perm N → ℝ) (g : Equiv.Perm (Slots N) → ℝ) :
    ∑ ρ, p.graphWeight f ρ * g ρ = ∑ σ ∈ p.group, ∑ τ, f τ * g (double σ τ) := by
  simp only [graphWeight,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [sum_eq_single_of_mem (double σ τ) (mem_univ _) (fun ρ _ ne => by simp [flag,ne])]
  simp [flag]

theorem graph_total (f : Perm N → ℝ) :
    ∑ ρ, p.graphWeight f ρ = (p.group.card:ℝ) * ∑ π, f π := by
  simpa only [mul_one,sum_const,nsmul_eq_mul] using p.graph_eq f (fun _ => 1)

end Painting

end Dilute.Route
