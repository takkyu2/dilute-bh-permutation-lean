module

public import Gas.Coins

/-!
# Exponential supply of marks in any usable subset
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

variable [Fintype ι] [Fintype Ω] [Nonempty Ω]

def Thick (p : Law (Finset ι)) (κ : ℝ) (S : Finset ι) :=
  p.avg (fun V => Real.exp (-hits S V)) ≤ Real.exp (-κ*S.card)

def yieldRate (r : ℝ) (m : ℕ) := r/2/2*(1/2)^m / (m:ℝ)^2

theorem yield_pos {r : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    0 < yieldRate r m := by unfold yieldRate;positivity

theorem from_solo (D : ι → Finset ι) (m : ℕ) (hm : 0 < m) (hd : ∀ i, (D i).card ≤ m)
    (hr : ∀ i ∈ S, i ∈ D i) (hs : ∀ i ∈ S, ∀ j ∈ D i, i ∈ D j)
    (a : (ι → Bool) → GasData ι Ω) {r : ℝ} (hp : 0 < r) (he : ∀ u, (a u).rate = r)
    (hf : ∀ u i, i ∈ S → solo D u i → i ∈ (a u).I) :
    Thick ((toss ι).mix fun u => (a u).law) (yieldRate r m) S := by
  obtain ⟨T,hT,ha,hc⟩ := apart_subset D m hd hr hs
  have hr' : r ≤ 1 := (he (fun _ => false)).symm.le.trans (a _).rate_le
  unfold Thick
  apply le_trans _ ((solo_product D hd (half_pos hp).le (by linarith : r/2 ≤ 1) ha).trans ?_)
  · rw [Law.mix_avg]
    apply Law.mono
    intro u
    let J := T.filter (solo D u)
    have hj : J ⊆ (a u).I := fun i hi =>
      hf u i (hT (mem_filter.mp hi).1) (mem_filter.mp hi).2
    have hh : J ⊆ S := (filter_subset _ _).trans hT
    apply le_trans _ (((a u).laplace hj).trans_eq ?_)
    · exact Law.mono _ fun V => Real.exp_le_exp.mpr (neg_le_neg (hits_le hh V))
    rw [he,← Real.exp_sum,← mul_sum,sum_flag]
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff,yieldRate]
  have hu : (S.card:ℝ) ≤ (T.card:ℝ)*(m:ℝ)^2 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left hu (yield_pos hp hm).le).trans_eq
    (by have : 0 < (m:ℝ) := by exact_mod_cast hm
        unfold yieldRate;field_simp)

omit [Fintype Ω] [Nonempty Ω] [DecidableEq ι] in
theorem Thick.few {p : Law (Finset ι)} {κ t : ℝ} (h : Thick p κ S) :
    p.avg (fun V => flag (hits S V < t)) ≤ Real.exp (t-κ*S.card) := by
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← Law.smul]
  apply Law.mono
  intro V
  rw [flag,← Real.exp_add]
  split
  next he => exact Real.one_le_exp (by linarith)
  exact (Real.exp_pos _).le

end Marks

end Dilute
