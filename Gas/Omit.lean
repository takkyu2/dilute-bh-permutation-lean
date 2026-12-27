module

public import Gas.Clip

/-!
# Deleting the interactions with another switch
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

theorem Switch.omit_sum {s q : Switch N} (h : s.avoids q) (f : Fin N → ℝ) :
    (∑ k ∈ s.out, f k) =
      (∑ k ∈ s.out ∩ q.out, f k) + (f q.i + f q.j) := by
  have H := q.split_sum (fun k => if k ∈ s.out then f k else 0)
  simp only [h.1,h.2,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter,inter_comm q.out] at H
  exact H.trans (add_comm _ _)

theorem boltzmann_delete {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ Real.exp (-x) - Real.exp (-(x+y)) ∧ Real.exp (-x) - Real.exp (-(x+y)) ≤ y := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)),?_⟩
  rw [neg_add,Real.exp_add,← mul_one_sub]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)] : 1-Real.exp (-y) ≤ y)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_left hy
      (Real.exp_le_one_iff.mpr (by linarith)))

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


def duo (u : Ω) := a.toll (X s.i) (Y s.i) u + a.toll (X s.j) (Y s.j) u

def contactPay (q : Switch N) (w : Family Ω N) :=
  a.duo s X Y (w q.i) + a.duo s X Y (w q.j)

theorem duo_nn (u : Ω) : 0 ≤ a.duo s X Y u := add_nonneg (a.nonneg _ _ _) (a.nonneg _ _ _)
theorem contact_nn (q : Switch N) (w : Family Ω N) : 0 ≤ a.contactPay s X Y q w :=
  add_nonneg (a.duo_nn _ _ _ _) (a.duo_nn _ _ _ _)

theorem contact_flip (q : Switch N) (w : Family Ω N) :
    a.contactPay s X (Y ∘ s.flip) q w = a.contactPay s X Y q w := by
  have h (u : Ω) : a.duo s X (Y ∘ s.flip) u = a.duo s X Y u := by
    simp only [duo,Function.comp_apply,s.first,s.second]
    exact a.cross _ _ _ _ _
  simp only [contactPay,h]

theorem panel_diff {q : Switch N} (hs : s.avoids q) (w : Family Ω N) :
    0 ≤ a.panel s X Y q.out w - a.panel s X Y univ w ∧
    a.panel s X Y q.out w - a.panel s X Y univ w ≤ H^2 * a.contactPay s X Y q w := by
  let x (u v : Ω) := Real.exp (-s.fee S.cost q.out w u v)
  let y (u v : Ω) := Real.exp (-s.fee S.cost univ w u v)
  let c (u v z : Ω) := S.cost u z + S.cost v z
  let p := a.free (X s.i) (Y s.i)
  let r := a.free (X s.j) (Y s.j)
  have hl (u v : Ω) : 0 ≤ x u v - y u v ∧
      x u v - y u v ≤ c u v (w q.i) + c u v (w q.j) := by
    have hh : s.fee S.cost univ w u v = s.fee S.cost q.out w u v +
        (c u v (w q.i) + c u v (w q.j)) := by
      unfold Switch.fee c
      rw [inter_univ,Switch.omit_sum hs,← add_assoc]
    unfold x y
    rw [hh]
    exact boltzmann_delete (fee_nn _ _ _ _ _) (add_nonneg
      (add_nonneg (S.repels _ _) (S.repels _ _)) (add_nonneg (S.repels _ _) (S.repels _ _)))
  have hr (z : Ω) : (p.avg fun u => r.avg fun v => c u v z) ≤ a.duo s X Y z := by
    simp only [c,Law.add,Law.const]
    exact add_le_add (a.pay _ _ _) (a.pay _ _ _)
  unfold panel
  rw [← mul_sub,← Law.sub]
  simp only [← Law.sub]
  refine ⟨mul_nonneg (direct_nn _ _ _ _) (p.nonneg fun u => r.nonneg fun v => (hl u v).1),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.direct_hi s X Y) (a.contact_nn _ _ _ _ _))
  apply mul_le_mul_of_nonneg_left _ (direct_nn _ _ _ _)
  refine (p.mono fun u => r.mono fun v => (hl u v).2).trans ?_
  simp only [Law.add]
  exact add_le_add (hr _) (hr _)

end Control

end Dilute
