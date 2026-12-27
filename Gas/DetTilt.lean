module

public import Gas.DetAverage

/-!
# Multiplicative finite differences and the killed transition matrix
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

variable (c : α → V) (D : Finset α) (π : Equiv.Perm α)

def killed (q : V → ℝ) : Matrix α α ℝ :=
  pick D ((fun i => q (c i) • averageRow c D π (c i)) + eye) eye

omit [Fintype V] in
theorem killed_det (q : V → ℝ) : (killed c D π q).det =
    ∑ T ∈ D.powerset, (∏ i ∈ T, q (c i)) * meanCoeff c D π T := by
  rw [killed,pick_add]
  refine sum_congr rfl fun T _ => ?_
  let s (i : α) := if i ∈ T then q (c i) else 1
  have h : pick T (fun i => q (c i) • averageRow c D π (c i)) eye =
      Matrix.of (fun i j => s i * pick T (averageRow c D π ∘ c) eye i j) := by
    ext i j
    by_cases e : i ∈ T <;> simp [pick_apply,e,s]
  have he : ∏ i, s i = ∏ i ∈ T, q (c i) := by
    simp [s]
  rw [h,det_mul_column,he,meanCoeff]

def productTest (f : V → ℕ → ℝ) (K : Finset α) :=
  ∏ v, f v (pool c K v).card

def ratios (f : V → ℕ → ℝ) (K : Finset α) (v : V) :=
  f v ((pool c K v).card + 1) / f v (pool c K v).card

variable {c D π}
structure Test (f : V → ℕ → ℝ) : Prop where
  nn : ∀ v n, 0 ≤ f v n
  down : ∀ v n, f v (n+1) ≤ f v n

variable {f : V → ℕ → ℝ} (a : Test f)
include a
omit [Fintype V] [Fintype α] [DecidableEq α] in
theorem Test.ratio (c : α → V) (K : Finset α) (v : V) :
    ratios c f K v ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (a.nn _ _) (a.nn _ _),?_⟩
  exact div_le_one_of_le₀ (a.down _ _) (a.nn _ _)

omit [Fintype V] [DecidableEq V] in
theorem Test.step (v : V) (n : ℕ) : f v (n+1) / f v n * f v n = f v (n+1) := by
  by_cases h : f v n = 0
  · have he := le_antisymm ((a.down v n).trans h.le) (a.nn v (n+1))
    simp [h,he]
  exact div_mul_cancel₀ _ h

omit [Fintype α] in
theorem Test.move (hn : i ∉ K) (ht : i ∉ T) (hs : ∀ j ∈ T, c j ≠ c i) :
    productTest c f (K ∪ insert i T) =
      ratios c f K (c i) * productTest c f (K ∪ T) := by
  have he : K ∪ insert i T = insert i (K ∪ T) := by ext; simp
  have hi : i ∉ pool c (K ∪ T) (c i) := by simp [in_pool,hn,ht]
  have hh : pool c (K ∪ T) (c i) = pool c K (c i) := by
    ext j
    simp only [in_pool,mem_union]
    specialize hs j
    tauto
  unfold productTest
  rw [he,← mul_prod_erase _ _ (mem_univ (c i)),← mul_prod_erase univ
    (fun v => f v (pool c (K ∪ T) v).card) (mem_univ (c i)),← mul_assoc]
  congr 1
  · have he' : pool c (insert i (K ∪ T)) (c i) = insert i (pool c (K ∪ T) (c i)) :=
      by simp [pool,filter_insert]
    rw [he',card_insert_of_notMem hi,hh,ratios,a.step]
  exact prod_congr rfl fun v hv => by simp [pool,filter_insert,(mem_erase.mp hv).1.symm]

omit [Fintype α] in
theorem Test.multiply (hd : Disjoint K T) (h : Set.InjOn c T) :
    productTest c f (K ∪ T) =
      (∏ i ∈ T, ratios c f K (c i)) * productTest c f K := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hm : i ∉ K := fun e => disjoint_left.mp hd e (mem_insert_self _ _)
    rw [a.move hm hi (fun j hj he => hi ((h (mem_insert_of_mem hj)
      (mem_insert_self _ _) he) ▸ hj)),prod_insert hi,mul_assoc,
        ih (Disjoint.mono_right (subset_insert _ _) hd) (h.mono (coe_subset.mpr (subset_insert _ _)))]

theorem Test.formula (hd : Disjoint K D) :
    ∑ T ∈ D.powerset, meanCoeff c D π T * productTest c f (K ∪ T) =
      productTest c f K * (killed c D π (ratios c f K)).det := by
  rw [killed_det,mul_sum]
  apply sum_congr rfl
  intro T ht
  by_cases h : Set.InjOn c T
  · rw [a.multiply (Disjoint.mono_right (mem_powerset.mp ht) hd) h];ring
  simp [repeated _ _ _ h]

end Dilute.Route
