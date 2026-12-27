module

public import Gas.SubsetWeight
public import Gas.Soft

/-!
# Weighted forgetting and the two endpoint quadratic forms
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable (e : Slots N k) (p : Landscape L)

def takeTags : Matrix (Config L (N-k)) (Config L N) ℝ :=
  Matrix.of fun Y X => if rest e X = Y then siteProd p (tags e X) else 0

def lowerSoft : Matrix (Fock L (N-k)) (Fock L N) ℝ :=
  (B L (N-k))ᵀ * (takeTags e p * B L N)

theorem lowerSoft_acts :
    B L (N-k) * lowerSoft e p = takeTags e p * B L N := by
  let U := takeTags e p * B L N
  have hi (m : Fock L N) (σ : Perm (N-k)) (Y : Config L (N-k)) :
      U.col m (Y ∘ σ) = U.col m Y := by
    have h (X : Config L k) : pack (assemble L e (X,Y ∘ σ)) = pack (assemble L e (X,Y)) :=
      assemble_pack e e (X,Y) (Equiv.refl _) σ
    change U (Y ∘ σ) m = U Y m
    simp only [U,Matrix.mul_apply,← Equiv.sum_comp (assemble L e),Fintype.sum_prod_type,
      takeTags,of_apply,rest_asm,tags_asm,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact sum_congr rfl fun X _ => by simp only [B,of_apply,h X]
  ext Y m
  exact congrFun (projection_fixes (hi m)) Y

abbrev Vec (L N : ℕ) := Fock L N → ℝ

theorem lowerSoft_pair (v : Vec L N) (w : Vec L (N-k)) :
    w ⬝ᵥ (lowerSoft e p *ᵥ v) =
      ∑ X, siteProd p (tags e X) * (B L N *ᵥ v) X * (B L (N-k) *ᵥ w) (rest e X) := by
  have ht (a : Config L N → ℝ) (b : Config L (N-k) → ℝ) :
      b ⬝ᵥ (takeTags e p *ᵥ a) = ∑ X, siteProd p (tags e X)*a X*b (rest e X) := by
    simp only [Matrix.mulVec,dotProduct,takeTags,of_apply,ite_mul,zero_mul,mul_sum,mul_ite,
      mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun X _ => by rw [sum_ite_eq,ite_eq_left (mem_univ _),mul_comm]
  rw [← B_pair, mulVec_mulVec,lowerSoft_acts,← mulVec_mulVec,ht]

def tilted (s : ℝ) (v : Vec L N) := ∑ m, Real.exp (s*countW p m)*v m^2

theorem tilted_eq (s : ℝ) (v : Vec L N) :
    (∑ X, Real.exp (s*countW p (pack X))*(B L N *ᵥ v) X^2) = tilted p s v := by
  have he := B_pair (diagonal (fun m => Real.exp (s*countW p m)) *ᵥ v) v
  simp only [dotProduct,B_diag,mulVec_diagonal,mul_assoc,← sq] at he
  exact he

theorem tilted_zero (v : Vec L N) : tilted p 0 v = v ⬝ᵥ v := by
  simp only [tilted,zero_mul,Real.exp_zero,one_mul,dotProduct,sq]

theorem tilted_nn (s : ℝ) (v : Vec L N) : 0 ≤ tilted p s v :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem split_cauchy {ι : Type} [Fintype ι] (b x y z : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, b i * x i * y i)^2 ≤
      (∑ i, b i * (Real.exp (-z i)*x i^2)) *
      (∑ i, b i * (Real.exp (z i)*y i^2)) := by
  let f (i) := Real.sqrt (b i) * Real.exp (-z i/2) * x i
  let q (i) := Real.sqrt (b i) * Real.exp (z i/2) * y i
  have h (i) : f i * q i = b i * x i * y i := by
    calc
      _ = Real.sqrt (b i)^2 * (Real.exp (-z i/2)*Real.exp (z i/2)) * x i * y i := by
        unfold f q; ring
      _ = _ := by rw [Real.sq_sqrt (hb _),← Real.exp_add,show -z i/2+z i/2=0 by ring,
        Real.exp_zero,mul_one]
  have he (u : ℝ) : Real.exp (u/2)^2 = Real.exp u := by
    rw [sq,← Real.exp_add,add_halves]
  have hs := sum_mul_sq_le_sq_mul_sq univ f q
  simp only [h] at hs
  simp only [f,q,mul_pow,he,Real.sq_sqrt (hb _),mul_assoc] at hs ⊢
  exact hs

end Dilute
