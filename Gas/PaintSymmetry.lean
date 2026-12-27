module

public import Gas.Paint

/-!
# Two-sided rematching gives right invariance on every vertex of the alternating graph
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {N k n : ℕ} {m d : ℝ}
open Sum

namespace Painting
variable {p : Painting N n} {f : Perm N → ℝ} {σ τ : Perm N}

theorem left_swap (σ τ : Perm N) (i j : Fin N) :
    double (σ*Equiv.swap i j) τ = double σ τ * Equiv.swap (inl i) (inl j) := by
  ext (k|k)
  · simp only [Equiv.Perm.mul_apply,onA,Equiv.swap_apply_def,Sum.inl.injEq]
    split_ifs <;> rfl
  simp [Equiv.swap_apply_def]

theorem right_swap (σ τ : Perm N) (i j : Fin N) :
    double σ (τ*Equiv.swap i j) = double σ τ * Equiv.swap (inr i) (inr j) := by
  ext (k|k)
  · simp [Equiv.swap_apply_def]
  simp only [Equiv.Perm.mul_apply,onB,Equiv.swap_apply_def,Sum.inr.injEq]
  split_ifs <;> rfl

theorem graph_A (p : Painting N n) (f : Perm N → ℝ) {i j}
    (h : p.grid.c (inl i) = p.grid.c (inl j)) (ρ) :
    p.graphWeight f (ρ * Equiv.swap (inl i) (inl j)) = p.graphWeight f ρ := by
  have hh : Clear p.T p.x (Equiv.swap i j) := clear_swap (Sum.inl.inj h)
  have he (σ : Perm N) (hs : σ ∈ p.group) : σ * Equiv.swap i j ∈ p.group :=
    p.member.mpr fun k => (p.member.mp hs _).trans (hh k)
  refine sum_bij' (fun σ _ => σ*Equiv.swap i j) (fun σ _ => σ*Equiv.swap i j)
    he he (by simp [mul_assoc]) (by simp [mul_assoc]) ?_
  intro σ _
  apply sum_congr rfl
  intro τ _
  have he' : ρ * Equiv.swap (inl i) (inl j) = double σ τ ↔ ρ = double (σ * Equiv.swap i j) τ := by
    rw [left_swap,← eq_mul_inv_iff_mul_eq];simp
  rw [he']

theorem left_action (a : TwoSided p.T p.U p.x p.y f) (h : Clear p.T p.x σ) (π) :
    f (σ * π) = f π := by
  simpa only [mul_one] using a.symmetry σ 1 h.within (fun _ _ => rfl) h.label (fun _ => rfl) π

theorem graph_B (a : TwoSided p.T p.U p.x p.y f) {i j}
    (h : p.grid.c (inr i) = p.grid.c (inr j)) (ρ) :
    p.graphWeight f (ρ * Equiv.swap (inr i) (inr j)) = p.graphWeight f ρ := by
  have hh : Clear p.U p.y (Equiv.swap i j) := clear_swap (Sum.inr.inj h)
  apply sum_congr rfl
  intro σ _
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun τ => ?_
  have h1 : f (τ * Equiv.swap i j) = f τ := by
    simpa only [one_mul] using a.symmetry 1 (Equiv.swap i j) (fun _ _ => rfl)
      hh.within (fun _ => rfl) hh.label τ
  have he : ρ * Equiv.swap (inr i) (inr j) = double σ τ ↔ ρ = double σ (τ * Equiv.swap i j) := by
    rw [right_swap,← eq_mul_inv_iff_mul_eq];simp
  simp only [Equiv.coe_mulRight,h1,he]

theorem graph_sym (a : TwoSided p.T p.U p.x p.y f) (I : Finset (Slots N)) :
    Symmetry p.grid.c I (p.graphWeight f) := by
  rintro (i|i) _ (j|j) _ h
  · exact p.graph_A f h
  · contradiction
  · contradiction
  exact graph_B a h

theorem graph_root (a : TwoSided p.T p.U p.x p.y f) : RootSym p.grid.rest (p.graphWeight f) := by
  intro i hi j hj
  simp only [Grid.in_rest,not_not] at hi hj
  exact graph_sym a univ _ (mem_univ _) _ (mem_univ _) (hi.trans hj.symm)

theorem graph_reduce (a : TwoSided p.T p.U p.x p.y f) (h : Equiv.Perm (Slots N) → ℝ)
    (g : Perm N → ℝ) (hh : ∀ σ ∈ p.group, ∀ τ, h (double σ τ) = g (σ*τ)) :
    ∑ ρ, p.graphWeight f ρ * h ρ = (p.group.card:ℝ) * ∑ π, f π * g π := by
  rw [graph_eq,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro σ hs
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  rw [hh _ hs,Equiv.coe_mulLeft,left_action a (p.member.mp hs)]

theorem tag_bias (a : TwoSided p.T p.U p.x p.y f) (e : Fin k ↪ Fin N)
    (ρ : Perm k) (i j : Fin k) :
    |∑ π, f π * diff e ρ i j π| ≤ ∑ π, f π * flag (¬Distinct e π p.outside) := by
  have hh := (graph_root a).bias (p.graph_nn a.nn) (e:=atB e)
    (fun l => (p.face (p.member.mp p.ident)).right _) ρ i j
  rw [graph_reduce a _ (diff e ρ i j) (fun σ _ τ => by simp only [diff,double_induces]),
    graph_reduce a _ (fun π => flag (¬Distinct e π p.outside)) (fun σ hs τ => by
      rw [(p.face (p.member.mp hs)).distinct]),abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr (card_pos.mpr ⟨1,p.ident⟩))

end Painting

end Dilute.Route
