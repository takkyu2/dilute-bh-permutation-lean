module

public import Gas.Poisson

/-!
# Positive weighted limits for prescribed count vectors
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n : ℕ → ℕ} {W : ℕ → Shape → ℝ} {u c : ℝ}

def EventuallyNonneg (n : ℕ → ℕ) (W : ℕ → Shape → ℝ) :=
  ∀ᶠ l in atTop, ∀ M ∈ classes (n l), 0 ≤ W l M

theorem resolve_one (hW : EventuallyNonneg n W) (f : Shape → ℕ) (m : ℕ)
    (h : ∀ t, Tendsto (fun l => E (n l) (fun M => ch (f M) t * W l M))
      atTop (𝓝 (powers u t * c))) :
    Tendsto (fun l => E (n l) (fun M => atom m (f M) * W l M))
      atTop (𝓝 (poisson u m * c)) := by
  refine factorial_atom m h fun R => ?_
  filter_upwards [hW] with l hl
  simp only [← E_scale,← E_sum,← E_sub]
  refine (E_abs _ _).trans (E_mono ?_)
  intro M hm
  simp only [← mul_assoc,← sum_mul,← sub_mul,abs_mul,abs_of_nonneg (hl M hm)]
  exact mul_le_mul_of_nonneg_right (atom_error m R (f M)) (hl M hm)

def jointPoisson (μ : Fin k → ℝ) (m : Counts k) := ∏ i, poisson (μ i) (m i)
def momentProduct (μ : Fin k → ℝ) (v : Counts k) := ∏ i, powers (μ i) (v i)
def point (m x : Counts k) := ∏ i, atom (m i) (x i)

theorem point_eq (m x : Counts k) : point m x = if x = m then 1 else 0 := by
  by_cases h : x = m
  · subst x;simp [point,atom]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem point_nn (m x : Counts k) : 0 ≤ point m x := prod_nonneg fun _ _ => atom_nn _ _

theorem resolve_counts (hW : EventuallyNonneg n W) (f : Shape → Counts k) (μ : Fin k → ℝ)
    (h : ∀ v, Tendsto (fun l => E (n l) (fun M => binomial v (f M) * W l M))
      atTop (𝓝 (momentProduct μ v * c))) (m : Counts k) :
    Tendsto (fun l => E (n l) (fun M => point m (f M) * W l M))
      atTop (𝓝 (jointPoisson μ m * c)) := by
  induction k generalizing W c with
  | zero => simpa [binomial,momentProduct,point,jointPoisson] using h m
  | succ k ih =>
    let x (M : Shape) : Counts k := fun i => f M i.succ
    let y : Counts k := fun i => m i.succ
    let ν (i : Fin k) := μ i.succ
    let P (t l : ℕ) (M : Shape) := ch (f M 0) t * W l M
    have hn (t : ℕ) : EventuallyNonneg n (P t) :=
      hW.mono fun l hl M hm => mul_nonneg (ch_nn _ _) (hl M hm)
    have hh (t : ℕ) (v : Counts k) :
        Tendsto (fun l => E (n l) (fun M => binomial v (x M) * P t l M))
          atTop (𝓝 (momentProduct ν v * (powers (μ 0) t * c))) := by
      have he (M : Shape) : binomial (@Fin.cons _ (fun _ => ℕ) t v) (f M) =
          binomial v (x M) * ch (f M 0) t := by
        rw [binomial,Fin.prod_univ_succ,mul_comm]
        simp only [Fin.cons_zero,Fin.cons_succ];rfl
      have hu : momentProduct μ (@Fin.cons _ (fun _ => ℕ) t v) =
          momentProduct ν v * powers (μ 0) t := by
        rw [momentProduct,Fin.prod_univ_succ,mul_comm]
        simp only [Fin.cons_zero,Fin.cons_succ];rfl
      simpa only [he,hu,P,mul_assoc] using h (@Fin.cons _ (fun _ => ℕ) t v)
    let D (l : ℕ) (M : Shape) := point y (x M) * W l M
    have ht (t : ℕ) : Tendsto (fun l => E (n l) (fun M => ch (f M 0) t * D l M))
        atTop (𝓝 (powers (μ 0) t * (jointPoisson ν y * c))) := by
      have he := ih (hn t) x ν (hh t) y
      simp only [P] at he
      simpa only [D,mul_left_comm (ch _ t),mul_left_comm (powers (μ 0) t)] using he
    have hd : EventuallyNonneg n D :=
      hW.mono fun l hl M hm => mul_nonneg (point_nn _ _) (hl M hm)
    have h1 (M : Shape) : point m (f M) = atom (m 0) (f M 0) * point y (x M) := Fin.prod_univ_succ _
    have h2 : jointPoisson μ m = poisson (μ 0) (m 0) * jointPoisson ν y := Fin.prod_univ_succ _
    simp only [h1,h2,mul_assoc]
    exact resolve_one hd (fun M => f M 0) _ ht

end Dilute
