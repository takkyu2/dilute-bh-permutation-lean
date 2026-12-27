module

public import Gas.Scatter

/-!
# Symmetric pair product and the exact single-slot ratio
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r : ℝ}

def others (i : Fin N) := univ.erase i

def neighboursProduct (g r : ℝ) (i : Fin N) (X : Config L N) (x : Site L) :=
  ∏ j ∈ others i, corr g r x (X j)

def jastrow (g r : ℝ) (X : Config L N) :=
  Real.sqrt (∏ i, neighboursProduct g r i X (X i))

theorem neighbours_pos (hg : 0 ≤ g) (hr : r^2 ≤ side L^2)
    (i : Fin N) (X : Config L N) (x : Site L) :
    0 < neighboursProduct g r i X x := prod_pos fun _ _ => corr_pos hg hr _ _

theorem jas_pos (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) :
    0 < jastrow g r X :=
  Real.sqrt_pos.mpr (prod_pos fun _ _ => neighbours_pos hg hr _ _ _)

theorem jas_symm (g r : ℝ) (σ : Perm N) (X : Config L N) :
    jastrow g r (X ∘ σ) = jastrow g r X := by
  unfold jastrow
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  have he (Y : Config L N) (i : Fin N) : neighboursProduct g r i Y (Y i) =
      ∏ j, if i=j then 1 else corr g r (Y i) (Y j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,one_mul]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1.symm).symm
  rw [he,he]
  exact Fintype.prod_equiv σ _ _ fun j => by simp

theorem jas_sq (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (X : Config L N) :
    jastrow g r X ^ 2 = ∏ i, neighboursProduct g r i X (X i) :=
  Real.sq_sqrt (prod_nonneg fun _ _ => (neighbours_pos hg hr _ _ _).le)

theorem others_ne {i j : Fin N} (h : j ∈ others i) : j ≠ i := (mem_erase.mp h).1

theorem neighbours_change (g r : ℝ) {i j : Fin N} (h : j ≠ i)
    (X : Config L N) (x : Site L) :
    neighboursProduct g r j (Function.update X i x) (Function.update X i x j) * corr g r (X i) (X j) =
      neighboursProduct g r j X (X j) * corr g r x (X j) := by
  have hi : i ∈ others j := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [Function.update_of_ne h]
  unfold neighboursProduct
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun k => corr g r (X j) (X k)) hi]
  have he (k) (hk : k ∈ (others j).erase i) : corr g r (X j) (Function.update X i x k) =
      corr g r (X j) (X k) := by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [prod_congr rfl he,Function.update_self,corr_symm _ _ (X j) x,corr_symm _ _ (X j) (X i)]
  ring

theorem neighbours_fixed (g r : ℝ) (i : Fin N) (X : Config L N) (x y : Site L) :
    neighboursProduct g r i (Function.update X i x) y = neighboursProduct g r i X y :=
  prod_congr rfl fun _ h => by rw [Function.update_of_ne (others_ne h)]

theorem jas_change (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (i : Fin N)
    (X : Config L N) (x : Site L) :
    jastrow g r (Function.update X i x) * neighboursProduct g r i X (X i) =
      jastrow g r X * neighboursProduct g r i X x := by
  apply (sq_eq_sq₀ (mul_pos (jas_pos hg hr _) (neighbours_pos hg hr _ _ _)).le
    (mul_pos (jas_pos hg hr _) (neighbours_pos hg hr _ _ _)).le).mp
  have hl := prod_congr (s₁ := others i) rfl (fun j hj =>
    neighbours_change g r (others_ne hj) X x)
  rw [prod_mul_distrib,prod_mul_distrib,← neighboursProduct,← neighboursProduct] at hl
  rw [mul_pow,mul_pow,jas_sq hg hr,jas_sq hg hr,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => neighboursProduct g r j X (X j)) (mem_univ i),
    Function.update_self,neighbours_fixed]
  unfold others at hl
  linear_combination neighboursProduct g r i X x * neighboursProduct g r i X (X i) * hl

end Dilute
