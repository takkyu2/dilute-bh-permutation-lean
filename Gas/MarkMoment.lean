module

public import Gas.MarkLaw
public import Gas.TipUpper

/-!
# A Laplace bound without independent marking
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

theorem success_exp {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : Prop) :
    Real.exp (-r * flag p) ≤ 1 - r/2 * flag p := by
  by_cases hp : p
  · simp only [flag,hp,ite_true,mul_one,Real.exp_neg]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp r)
      (show 0 ≤ 1-r/2 by linarith),mul_nonneg hr (sub_nonneg.mpr hr')]
  simp [flag,hp]

def hits (S T : Finset ι) := ∑ i ∈ S, flag (i ∈ T)

theorem hits_card (S T : Finset ι) : hits S T = ((S ∩ T).card:ℝ) := by
  simp only [hits,sum_flag,filter_mem_eq_inter]

omit [DecidableEq ι] in
theorem hits_le (hs : S ⊆ I) (T) : hits S T ≤ hits I T :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => flag_nn _)

theorem hits_insert (hi : i ∉ S) (T) : hits S (insert i T) = hits S T := by
  apply sum_congr rfl
  intro j hj
  have hn : j ≠ i := fun h => hi (h ▸ hj)
  simp [hn]

variable [Fintype ι] [Fintype Ω] [Nonempty Ω]

namespace GasData
variable (a : GasData ι Ω)

theorem laplace (h : S ⊆ a.I) :
    a.law.avg (fun T => Real.exp (-hits S T)) ≤ Real.exp (-(a.rate/2)*S.card) := by
  induction S using Finset.induction_on with
  | empty => simp [hits,Law.const]
  | @insert i S hi ih =>
    let f (T) := Real.exp (-hits S T)
    have hu := a.hit (h (mem_insert_self i _)) f (fun _ => (Real.exp_pos _).le)
      (fun _ => by simp [f,hits_insert hi])
    have he T : Real.exp (-hits (insert i S) T) ≤ f T - (1/2)*(f T * flag (i ∈ T)) := by
      rw [show hits (insert i S) T = hits S T + flag (i ∈ T) from
        (sum_insert hi).trans (add_comm _ _),neg_add,Real.exp_add]
      have hs := success_exp (r:=1) zero_le_one le_rfl (i ∈ T)
      rw [neg_one_mul] at hs
      exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by unfold f;ring)
    apply (a.law.mono he).trans
    rw [Law.sub,Law.smul,card_insert_of_notMem hi,Nat.cast_succ,mul_add,mul_one,add_comm,
      Real.exp_add]
    apply le_trans (show _ ≤ (1-a.rate/2)*a.law.avg f by linarith only [hu])
    have hh : 1-a.rate/2 ≤ Real.exp (-(a.rate/2)) := by
      linarith only [Real.add_one_le_exp (-(a.rate/2))]
    exact mul_le_mul hh (ih (fun _ hj => h (mem_insert_of_mem hj)))
      (a.law.nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

end GasData
end Marks

end Dilute
