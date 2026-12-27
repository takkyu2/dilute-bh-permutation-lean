module

public import Gas.Local

/-!
# The elementary symmetric polynomial on a fixed set of named slots
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def siteProd (p : Landscape L) (X : Config L N) : ℝ := ∏ i, p (X i)

theorem siteProd_sum (p : Landscape L) :
    (∑ X : Config L k, siteProd p X) = (∑ x, p x)^k := by
  unfold siteProd
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Site L) (fun _ => p),prod_const,card_univ,
    Fintype.card_fin]

theorem slots_subset {I : Finset (Fin N)} (hi : I.card = k) :
    ∃ d : Slots N k, ∀ f : Fin N → ℝ, (∏ i ∈ I, f i) = ∏ j, f (d (.inl j)) := by
  subst k
  obtain ⟨u,hu,he⟩ := enumerate I
  obtain ⟨d,hd⟩ := slot_extension hu
  exact ⟨d,fun f => by simp only [hd,he]⟩

theorem count_split (e : Slots N k) (p : Landscape L) (X : Config L N) :
    countW p (pack X) = countW p (pack (tags e X)) + countW p (pack (rest e X)) := by
  simp only [count_labels]
  exact sum_slots e (fun i => p (X i))

theorem count_cap (p : Landscape L) (hp : ∀ x, p x ≤ 1) (m : Fock L k) :
    countW p m ≤ k := by
  obtain ⟨X,rfl⟩ := pack_surjective _ _ m
  rw [count_labels]
  exact (sum_le_sum (s:=univ) fun i _ => hp (X i)).trans_eq (by simp)

theorem subset_factor (e : Slots N k) (p : Landscape L) (F : Fock L N → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ m, 0 ≤ F m) {s : ℝ} (hs : 0 ≤ s) :
    (N.choose k : ℝ) * s^k * (∑ X, siteProd p (tags e X) * F (pack X)) ≤
      ∑ X, Real.exp (s * countW p (pack X)) * F (pack X) := by
  let Q := (univ : Finset (Fin N)).powersetCard k
  have he (I : Finset (Fin N)) (hi : I ∈ Q) :
      (∑ X, (∏ i ∈ I, s * p (X i)) * F (pack X)) =
        s^k * (∑ X, siteProd p (tags e X) * F (pack X)) := by
    obtain ⟨d,hd⟩ := slots_subset (mem_powersetCard.mp hi).2
    rw [← Equiv.sum_comp (assemble L d),← Equiv.sum_comp (assemble L e)
      (fun X => siteProd p (tags e X) * F (pack X)),mul_sum]
    apply sum_congr rfl
    rintro ⟨U,V⟩ _
    rw [hd,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,assemble_same e d,
      tags_asm,mul_assoc]
    simp only [assemble_apply,siteProd,Sum.elim_inl]
  have hq := sum_congr (rfl : Q = Q) he
  simp only [sum_const,Q,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc] at hq
  rw [mul_assoc] at hq
  rw [mul_assoc,← hq,sum_comm]
  apply sum_le_sum
  intro X _
  rw [← sum_mul,count_labels,mul_sum,Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  apply le_trans _ (prod_le_prod₀ (s:=univ) (f:=fun i => 1+s*p (X i))
    (fun i _ => add_nonneg zero_le_one (mul_nonneg hs (hp _)))
    fun i _ => (add_comm _ _).le.trans (Real.add_one_le_exp _))
  rw [prod_one_add]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_powerset.mpr (mem_powersetCard.mp hi).1)
    (fun _ _ _ => prod_nonneg fun _ _ => mul_nonneg hs (hp _))

end Dilute
