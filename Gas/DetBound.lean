module

public import Gas.DetResistance

/-!
# Successive vertex tests for the entire finite graph
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def control (C : ℝ) (f : V → ℕ → ℝ) :=
  ∀ v n, f v (n+1) + 4*C*(f v n - f v (n+1)) ≤ 1

variable {c : α → V} {D : Finset α} {C : ℝ} {v : V} {f : V → ℕ → ℝ}
variable (a : Test f) (hc : 0 ≤ C) (hctrl : control C f)
include a hc hctrl

theorem Test.stages (I : Finset V) (K : Finset α) (h : ∀ v,
    (∀ n, f v n = 1) ∨ Resistance c D π C v) :
    let q (z : V) := if z ∈ I then ratios c f K z else 1
    0 ≤ (killed c D π q).det ∧
    (∏ v ∈ I, f v (pool c K v).card) * (killed c D π q).det ≤ (killed c D π 1).det := by
  induction I using Finset.induction_on with
  | empty => simp only [notMem_empty,ite_false,prod_empty,one_mul];exact ⟨base_nn c D π,le_rfl⟩
  | @insert v I hi ih =>
    let q (z : V) := if z ∈ I then ratios c f K z else 1
    let r := ratios c f K v
    let n := (pool c K v).card
    have hq (z : V) : q z ∈ Set.Icc (0:ℝ) 1 := by
      unfold q;split
      · exact a.ratio _ _ _
      exact ⟨zero_le_one,le_rfl⟩
    have hv : q v = 1 := by simp [q,hi]
    have he : (fun z => if z ∈ insert v I then ratios c f K z else 1) = Function.update q v r := by
      funext z
      by_cases hz : z = v <;> simp [q,hz,r]
    have hr := a.ratio c K v
    have hs : ∃ s ∈ Set.Icc (0:ℝ) (4*C),
        (killed c D π (Function.update q v r)).det = (killed c D π q).det * (r+(1-r)*s) := by
      rcases h v with g|g
      · have e : r = 1 := by simp [r,ratios,g]
        refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
        rw [e,← hv,Function.update_eq_self,hv];ring
      exact g.factor hc hq hv r
    obtain ⟨s,hs,he'⟩ := hs
    have hn : 0 ≤ r + (1-r)*s :=
      add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) hs.1)
    have ht : f v n * (r+(1-r)*s) ≤ 1 := by
      have ha : r * f v n = f v (n+1) := a.step _ _
      have hp := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr (a.down v n))
      linarith only [hctrl v n,hp,ha,congrArg (fun x => x*s) ha]
    dsimp only
    rw [he,he',prod_insert hi]
    refine ⟨mul_nonneg ih.1 hn,le_trans ?_ ih.2⟩
    have hp := mul_nonneg (prod_nonneg (s:=I) (fun v _ => a.nn v (pool c K v).card)) ih.1
    apply le_trans _ (mul_le_of_le_one_right hp ht)
    apply le_of_eq;dsimp only [n,q,r];ring

end Dilute.Route
