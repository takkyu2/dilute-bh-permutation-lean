module

public import BH.Sectors

@[expose] public section
noncomputable section

/-!
## Comparison of a time slab with two endpoint tests and a reverse trace
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

theorem scalar_slab {β r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ β) (e d x y : ℝ) :
    2*(weight e (β-r)*(x*(weight d r * y))) ≤
      weight e β * (x*x) + weight e β * (y*y) + weight d β * (y*y) := by
  let a := weight e β
  let b := weight d β
  let c := weight e (β-r) * weight d r
  have ha : 0 < a := weight_pos _ _
  have hb : 0 < b := weight_pos _ _
  have hh : c^2 ≤ a*(a+b) := by
    rw [sq,mul_add]
    rcases le_total e d with he|he
    · apply le_add_of_le_of_nonneg _ (mul_nonneg ha.le hb.le)
      simp only [c,a,weight,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left he hr]
    · apply le_add_of_nonneg_of_le (mul_nonneg ha.le ha.le) _
      simp only [c,a,b,weight,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr he)]
  apply le_of_mul_le_mul_left _ ha
  have hx := sq_nonneg (a*x-c*y)
  have hy := mul_le_mul_of_nonneg_right hh (sq_nonneg y)
  unfold c a b at *
  linarith only [hx,hy]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem slab_cross {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) {D R : SqR κ} {F : κ → ℝ} (hr : Rᵀ * R = 1)
    (hd : D = R * diagonal F * Rᵀ) (β r : ℝ) (C S : Matrix κ ι ℝ) :
    (thermal A (β-r) * (Cᵀ * (thermal D r * S))).trace =
      ∑ i, ∑ j, weight (E i) (β-r)*((Rᵀ*C*U) j i * (weight (F j) r * (Rᵀ*S*U) j i)) := by
  rw [thermal_contract hu ha _ hr,thermal_form hr hd]
  have hh : Rᵀ * (R * diagonal (fun j => weight (F j) r) * Rᵀ * S) * U =
      diagonal (fun j => weight (F j) r) * (Rᵀ*S*U) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [hh,diagonal_mul]

theorem slab_interpolate {A : SqR ι} {D : SqR κ} (ha : Aᵀ = A) (hd : Dᵀ = D)
    {β r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ β) (C S : Matrix κ ι ℝ) :
    2 * (thermal A (β-r) * (Cᵀ * (thermal D r * S))).trace ≤
      (thermal A β * (Cᵀ*C)).trace + (thermal A β * (Sᵀ*S)).trace +
      (thermal D β * (S*Sᵀ)).trace := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  obtain ⟨R,F,hR,hf⟩ := split_real hd
  have hh := thermal_contract hR hf β hu Sᵀ Sᵀ
  have he' : Uᵀ * Sᵀ * R = (Rᵀ * S * U)ᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [transpose_transpose,he',sum_comm] at hh
  rw [slab_cross hu he hR hf,thermal_contract hu he β hR,thermal_contract hu he β hR,hh]
  simp only [transpose_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => scalar_slab hr hr' _ _ _ _

end

section

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

def short (A : Matrix ι κ ℝ) : Prop :=
  ∀ v : κ → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2

theorem short_transpose {A : Matrix ι κ ℝ} (h : short A) : short Aᵀ := by
  intro v
  let u := Aᵀ *ᵥ v
  have he : v ⬝ᵥ (A *ᵥ u) = ∑ i, u i ^ 2 := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    simp only [u,dotProduct,sq]
  have hx : 2 * (v ⬝ᵥ (A *ᵥ u)) ≤ (∑ i, v i ^ 2) + ∑ i, (A *ᵥ u) i ^ 2 := by
    rw [dotProduct,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (v i - (A *ᵥ u) i)]
  change ∑ i, u i ^ 2 ≤ _
  linarith only [hx,he,h u]

variable [DecidableEq ι]

theorem thermal_short {A : SqR ι} (ha : Aᵀ = A) (β : ℝ) {T : Matrix ν κ ℝ} (ht : short T)
    (F : Matrix κ ι ℝ) :
    (thermal A β * ((T*F)ᵀ*(T*F))).trace ≤ (thermal A β * (Fᵀ*F)).trace := by
  classical
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_contract hu he β (R := 1) (by simp),thermal_contract hu he β (R := 1) (by simp)]
  simp only [transpose_one,Matrix.one_mul,← sq,← mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  rw [Matrix.mul_assoc]
  exact ht ((F*U).col i)

end
variable {L N : ℕ}

abbrev Slots (N k : ℕ) := Fin k ⊕ Fin (N-k) ≃ Fin N

variable {k : ℕ}

def firstSlots (hk : k ≤ N) : Slots N k :=
  finSumFinEquiv.trans (finCongr (by omega : k+(N-k) = N))

def assemble (L : ℕ) (e : Slots N k) :
    Labels L k × Labels L (N-k) ≃ Labels L N :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (N-k)) (Site L)).symm.trans
    (Equiv.arrowCongr e (Equiv.refl (Site L)))

theorem assemble_apply (e : Slots N k) (X : Labels L k × Labels L (N-k)) (i) :
    assemble L e X (e i) = Sum.elim X.1 X.2 i := by
  unfold assemble
  rw [Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Function.comp_apply,
    e.symm_apply_apply]
  rfl

theorem assemble_pack (e d : Slots N k) (X : Labels L k × Labels L (N-k))
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin (N-k))) :
    pack (assemble L d (X.1 ∘ σ,X.2 ∘ τ)) = pack (assemble L e X) := by
  let f := (d.symm.trans (Equiv.sumCongr σ τ)).trans e
  have he : assemble L d (X.1 ∘ σ,X.2 ∘ τ) = assemble L e X ∘ f := by
    ext i : 1
    obtain ⟨i,rfl⟩ := d.surjective i
    rw [Function.comp_apply,show f (d i) = e (Equiv.sumCongr σ τ i) from by simp [f],
      assemble_apply,assemble_apply]
    cases i <;> rfl
  rw [he,pack_perm]

theorem assemble_same (e d : Slots N k) (X : Labels L k × Labels L (N-k)) :
    pack (assemble L d X) = pack (assemble L e X) :=
  assemble_pack e d X (Equiv.refl _) (Equiv.refl _)

end BH

end
