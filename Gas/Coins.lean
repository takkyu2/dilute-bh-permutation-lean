module

public import Gas.Clearance
public import Gas.MarkMoment

/-!
# Independent coin tests on disjoint neighborhoods
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

def coin : Law Bool where
  pm _ := 1/2
  nn _ := by norm_num
  mass := by norm_num [Fintype.sum_bool]

def bit (i j : ι) := if j = i then true else false
def solo (D : ι → Finset ι) (u : ι → Bool) (i : ι) := ∀ j ∈ D i, u j = bit i j

variable [Fintype ι]
def toss (ι : Type) [DecidableEq ι] [Fintype ι] := Law.pi (fun _ : ι => coin)

variable (D : ι → Finset ι)

theorem solo_probability (i : ι) :
    (toss ι).avg (fun u => flag (solo D u i)) = (1/2:ℝ)^(D i).card := by
  have he (u : ι → Bool) :
      flag (solo D u i) = ∏ j ∈ D i, flag (u j = bit i j) := by
    by_cases h : solo D u i
    · rw [prod_eq_one (fun j hj => by simp [flag,h j hj])]
      simp [flag,h]
    rw [show flag (solo D u i) = 0 by simp [flag,h]]
    unfold solo at h
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact (prod_eq_zero hj (by simp [flag,he])).symm
  have hp (j) : coin.avg (fun b => flag (b = bit i j)) = 1/2 := by
    unfold Law.avg
    change (∑ b : Bool, flag (b = bit i j) * (1/2:ℝ)) = _
    simp [flag,ite_mul]
  simp only [he,toss,Law.pi_subprod _ _ (fun j b => flag (b = bit i j)),hp,prod_const]

theorem solo_one {m : ℕ} (hd : ∀ i, (D i).card ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (i : ι) :
    (toss ι).avg (fun u => Real.exp (-r * flag (solo D u i))) ≤
      Real.exp (-(r/2 * (1/2)^m)) := by
  apply ((toss ι).mono fun u => success_exp hr hr' (solo D u i)).trans
  rw [Law.sub,Law.const,Law.smul,solo_probability]
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (hd i)
  linarith only [mul_le_mul_of_nonneg_left hp hr,Real.add_one_le_exp (-(r/2*(1/2)^m))]

omit [Fintype ι] in
theorem local_pattern (i : ι) (r : ℝ) :
    Knows (D i) (fun u => Real.exp (-r * flag (solo D u i))) := by
  intro u v h
  have he : solo D u i ↔ solo D v i :=
    ⟨fun e j hj => (h j hj).symm.trans (e _ hj),fun e j hj => (h j hj).trans (e _ hj)⟩
  simp only [he]

theorem solo_product {m : ℕ} (hd : ∀ i, (D i).card ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (ha : Apart D T) :
    (toss ι).avg (fun u => ∏ i ∈ T, Real.exp (-r * flag (solo D u i))) ≤
      Real.exp (-(r/2 * (1/2)^m)*T.card) := by
  induction T using Finset.induction_on with
  | empty => simp [Law.const]
  | @insert i T hi ih =>
    have ht : T ⊆ insert i T := subset_insert _ _
    let F (u) := ∏ j ∈ T, Real.exp (-r * flag (solo D u j))
    have hk : Knows (T.biUnion D) F := by
      intro u v e
      exact prod_congr rfl fun j hj => local_pattern D j r u v
        (fun k hk => e _ (mem_biUnion.mpr ⟨j,hj,hk⟩))
    have hs : Disjoint (D i) (T.biUnion D) := by
      refine disjoint_left.mpr fun k hk h => ?_
      obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (ha _ (mem_insert_self i T) _ (ht hj)
        (fun h => hi (h.symm ▸ hj))) hk he
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,mul_add,mul_one,
      add_comm (_ * (T.card:ℝ)),Real.exp_add]
    rw [toss,Law.pi_indep _ hs (local_pattern D i r) hk]
    exact mul_le_mul (solo_one D hd hr hr' i)
      (ih (fun _ hj _ hk => ha _ (ht hj) _ (ht hk)))
      ((toss ι).nonneg (fun u => prod_nonneg fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le

end Marks

end Dilute
