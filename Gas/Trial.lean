module

public import Gas.Jastrow
public import Gas.Fibres

/-!
# Normalized Jastrow trial state and its conditional probabilities
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r : ℝ}

def loss (L N : ℕ) (g r : ℝ) := 2 * g * N * r^2 / volume L

theorem loss_nn (L N : ℕ) (hg : 0 ≤ g) (r : ℝ) : 0 ≤ loss L N g r :=
  div_nonneg (by positivity) (volume_pos _).le

theorem union_estimate {ι : Type} (I : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    1 - (∏ i ∈ I, f i)^2 ≤ 2 * ∑ i ∈ I, (1-f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [prod_insert hj,sum_insert hj,mul_pow,mul_add 2]
    have hm := prod_le_one₀ (s := I) (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    have hn : 0 ≤ ∏ i ∈ I, f i := prod_nonneg fun _ _ => (hf _).1
    have he : (∏ i ∈ I, f i)^2 ≤ 1 := by nlinarith
    have ht : f j ^ 2 ≤ 1 := by nlinarith [(hf j).1,(hf j).2]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht),sq_nonneg (1-f j)]

theorem neighbours_mass (hg : 0 ≤ g) (hr : r^2 ≤ side L^2)
    (i : Fin N) (X : Config L N) :
    volume L * (1 - loss L N g r) ≤ ∑ x, neighboursProduct g r i X x ^ 2 := by
  have hh := sum_le_sum (s := univ) (fun x : Site L => fun _ =>
    union_estimate (others i) (fun j => corr g r x (X j))
      (fun j => ⟨(corr_pos hg hr _ _).le,corr_top hg _ _ _⟩))
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum] at hh
  have hi (j : Fin N) : ∑ x, (1-corr g r x (X j)) ≤ g*r^2 := by
    simpa only [corr_symm _ _ (X j)] using corr_sum L hg r (X j)
  have hu := sum_le_sum (s := others i) fun j _ => hi j
  rw [sum_comm, sum_const,nsmul_eq_mul] at hu
  have hm := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_finset_fin_le (others i)) : ((others i).card:ℝ) ≤ N)
    (show 0 ≤ g*r^2 by positivity)
  rw [loss,mul_sub,mul_one,mul_div_cancel₀ _ (volume_pos _).ne']
  unfold neighboursProduct
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  unfold volume
  linarith only [hh,hu,hm]

def trialMass (L N : ℕ) (g r : ℝ) := ∑ X : Config L N, jastrow g r X ^ 2

theorem trial_pos (N : ℕ) (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) :
    0 < trialMass L N g r := sum_pos (fun _ _ => sq_pos_of_pos (jas_pos hg hr _)) univ_nonempty

def trialLaw (L N : ℕ) (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) : Law (Config L N) where
  pm X := jastrow g r X ^ 2 / trialMass L N g r
  nn _ := div_nonneg (sq_nonneg _) (trial_pos N hg hr).le
  mass := by rw [← sum_div];exact div_self (trial_pos N hg hr).ne'

theorem neighbours_upper (hg : 0 ≤ g) (hr : r^2 ≤ side L^2)
    (i j : Fin N) (hij : i ≠ j) (X : Config L N) (x : Site L) :
    neighboursProduct g r i X x ^ 2 ≤ corr g r x (X j) := by
  have h0 := (neighbours_pos hg hr i X x).le
  have h1 : neighboursProduct g r i X x ≤ 1 :=
    prod_le_one₀ (fun _ _ => (corr_pos hg hr _ _).le) (fun _ _ => corr_top hg _ _ _)
  refine (show neighboursProduct g r i X x ^ 2 ≤ neighboursProduct g r i X x by nlinarith).trans ?_
  rw [neighboursProduct,← mul_prod_erase _ _ (show j ∈ others i from
    mem_erase.mpr ⟨hij.symm,mem_univ _⟩)]
  exact mul_le_of_le_one_right (corr_pos hg hr _ _).le
    (prod_le_one₀ (fun _ _ => (corr_pos hg hr _ _).le) (fun _ _ => corr_top hg _ _ _))

theorem trial_fixed (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (i : Fin N)
    (X : Config L N) (x : Site L) :
    (trialLaw L N hg hr).pm (Function.update X i x) =
    ((trialLaw L N hg hr).pm X / neighboursProduct g r i X (X i)^2) *
      neighboursProduct g r i X x ^ 2 := by
  have ht := trial_pos N hg hr
  have hp := neighbours_pos hg hr i X (X i)
  simp only [trialLaw]
  field_simp
  rw [← mul_pow,← mul_pow, jas_change hg hr]

theorem trial_average (hg : 0 ≤ g) (hr : r^2 ≤ side L^2)
    (hu : loss L N g r ≤ 1/2) (i : Fin N) (X : Config L N) :
    (trialLaw L N hg hr).pm X / neighboursProduct g r i X (X i)^2 ≤
      (1+2*loss L N g r)/volume L * ∑ y, (trialLaw L N hg hr).pm (Function.update X i y) := by
  simp_rw [trial_fixed]
  rw [← mul_sum,mul_left_comm]
  refine le_mul_of_one_le_right (div_nonneg ((trialLaw _ _ _ _).nn _) (sq_nonneg _)) ?_
  have hm := loss_nn L N hg r
  have hv := volume_pos L
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (neighbours_mass hg hr i X) (by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ hv.ne']
  nlinarith

theorem trial_local (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (hu : loss L N g r ≤ 1/2) :
    Local (trialLaw L N hg hr) 2 := by
  refine local_of_fibre _ (by norm_num) ?_
  intro i X x
  have h := neighbours_pos hg hr i X x
  have h' : neighboursProduct g r i X x ≤ 1 :=
    prod_le_one₀ (fun _ _ => (corr_pos hg hr _ _).le) (fun _ _ => corr_top hg _ _ _)
  rw [trial_fixed]
  have q := trial_average hg hr hu i X
  exact (mul_le_of_le_one_right (div_nonneg ((trialLaw _ _ _ _).nn _) (sq_nonneg _))
    (pow_le_one₀ h.le h')).trans (q.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (volume_pos L).le)
        (sum_nonneg fun _ _ => (trialLaw _ _ _ _).nn _)))

theorem trial_pair (hg : 0 ≤ g) (hr : r^2 ≤ side L^2) (hu : loss L N g r ≤ 1/2)
    (i j : Fin N) (hij : i ≠ j) :
    ((trialLaw L N hg hr).avg fun X => walk L (r^2) (X i) (X j) / corr g r (X i) (X j)) ≤
      (1 + 2*loss L N g r) / volume L := by
  apply fibre_test _ i
  intro X
  have h (x : Site L) :
      walk L (r^2) x (X j) / corr g r x (X j) * (trialLaw L N hg hr).pm (Function.update X i x) ≤
      ((trialLaw L N hg hr).pm X / neighboursProduct g r i X (X i)^2) * walk L (r^2) x (X j) := by
    rw [trial_fixed,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ((trialLaw _ _ _ _).nn _) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (neighbours_upper hg hr i j hij X x)
      (div_nonneg (walk_nonneg (sq_nonneg _) _ _) (corr_pos hg hr _ _).le)).trans_eq
        (div_mul_cancel₀ _ (corr_pos hg hr _ _).ne')
  simp only [Function.update_self,Function.update_of_ne hij.symm]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [← mul_sum,walk_col,mul_one]
  exact trial_average hg hr hu i X

end Dilute
