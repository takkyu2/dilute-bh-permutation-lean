module

public import Gas.PaintSymmetry

/-!
# Cell populations and common marked names imply the required directed supplies
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {N k n : ℕ} {m d : ℝ}
open Sum

namespace Painting
variable {p : Painting N n} {f : Perm N → ℝ} {σ τ : Perm N}

def common (x y : Fin N → Site n) (z w : Site n) :=
  univ.filter (fun i => x i = z ∧ y i = w)

def Loaded (p : Painting N n) (m d : ℝ) : Prop :=
  (∀ z, ((pool p.x univ z).card:ℝ) ≤ d) ∧
  (∀ w, ((pool p.y univ w).card:ℝ) ≤ d) ∧
  (∀ z w, link z w → m ≤ Marks.hits (common p.x p.y z w ∩ p.T) p.U)

theorem Loaded.cap (a : p.Loaded m d) (v) (hv : v ∈ p.grid.active) : p.grid.size v ≤ d := by
  rcases p.grid.active_cases hv with ⟨x,rfl⟩|⟨y,rfl⟩
  · apply le_trans _ (a.1 x)
    rw [Grid.size,Nat.cast_le]
    have hh : pool p.grid.c univ (p.grid.A x) ⊆ (pool p.x univ x).image inl := by
      rintro (i|i) hi
      · exact mem_image.mpr ⟨i,(in_pool _ _).mpr
          ⟨mem_univ _,((ink_iff _ _ _ _).mp (Sum.inl.inj ((in_pool _ _).mp hi).2)).2⟩,rfl⟩
      simp [grid,in_pool] at hi
    exact (card_le_card hh).trans card_image_le
  apply le_trans _ (a.2.1 y)
  rw [Grid.size,Nat.cast_le]
  have hh : pool p.grid.c univ (p.grid.B y) ⊆ (pool p.y univ y).image inr := by
    rintro (i|i) hi
    · simp [grid,in_pool] at hi
    exact mem_image.mpr ⟨i,(in_pool _ _).mpr
      ⟨mem_univ _,((ink_iff _ _ _ _).mp (Sum.inr.inj ((in_pool _ _).mp hi).2)).2⟩,rfl⟩
  exact (card_le_card hh).trans card_image_le

theorem Loaded.supply (a : p.Loaded m d) (hs : σ ∈ p.group) (τ : Perm N) :
    p.grid.Supply (double σ τ) m d := by
  refine ⟨?_,a.cap⟩
  intro z w hl
  apply le_trans (a.2.2 z w hl)
  rw [Marks.hits_card,Nat.cast_le]
  apply card_le_card_of_injOn (fun i => Sum.inl (σ.symm i)) _
    (fun _ _ _ _ he => σ.symm.injective (Sum.inl.inj he))
  intro i hi
  obtain ⟨hh,hu⟩ := mem_inter.mp hi
  obtain ⟨hi,ht⟩ := mem_inter.mp hh
  obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
  have he := p.member.mp hs (σ.symm i)
  rw [Equiv.apply_symm_apply] at he
  change inl (σ.symm i) ∈ p.grid.bundle (double σ τ) z w
  rw [Grid.in_bundle,onA,Equiv.apply_symm_apply]
  exact ⟨congrArg inl (he.symm.trans ((ink_iff _ _ _ _).mpr ⟨ht,hx⟩)),
    congrArg inr ((ink_iff _ _ _ _).mpr ⟨hu,hy⟩)⟩

theorem Loaded.support (a : p.Loaded m d) (ρ) (h : p.graphWeight f ρ ≠ 0) :
    p.grid.Supply ρ m d := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro σ hs
  apply sum_eq_zero
  intro τ _
  have he : ρ ≠ double σ τ := fun e => hn (e ▸ a.supply hs τ)
  simp [flag,he]

theorem Loaded.peak (a : p.Loaded m d) (hf : TwoSided p.T p.U p.x p.y f)
    {r C t : ℝ} (b : Budget n m d r C t) :
    ∑ π, f π * Route.peak (dest π p.outside) p.U ≤ (∑ π, f π) * (volume n*t) := by
  have hh := Grid.peak_bound (graph_sym hf p.grid.rest) (p.graph_nn hf.nn) (a.support (f:=f)) a.cap b
  rw [graph_eq,graph_total,mul_assoc] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (p.group.card:ℝ) from
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,p.ident⟩))
  apply le_trans _ hh
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro σ hs
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  apply sum_le_sum
  intro τ _
  rw [Equiv.coe_mulLeft,left_action hf (p.member.mp hs)]
  exact mul_le_mul_of_nonneg_left ((p.face (p.member.mp hs)).peak_bound τ p.U _ p.B_marks) (hf.nn _)

end Painting

end Dilute.Route
