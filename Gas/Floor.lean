module

public import Gas.Panel

/-!
# Uniform lower and upper bounds on two-path partition functions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}
namespace Control
variable (a : Control S N H) (s : Switch N) (X Y : Config L N)


def floorWeight (H : ℝ) := H⁻¹^2 * Real.exp (-(4*H))

theorem floor_pos (h : 0 < H) : 0 < floorWeight H := by unfold floorWeight; positivity

theorem direct_nn (S : Segment L Ω) (s : Switch N) (X Y : Config L N) :
    0 ≤ direct S s X Y := by
  unfold direct unitWeight
  have h (x y : Site L) : 0 ≤ volume L * S.single (fun _ => 1) x y :=
    mul_nonneg (volume_pos _).le (S.single_nn (fun _ => zero_le_one) x y)
  exact mul_nonneg (h _ _) (h _ _)

include a in
theorem direct_hi : direct S s X Y ≤ H^2 := by
  rw [sq]
  exact mul_le_mul (a.high _ _) (a.high _ _)
    (mul_nonneg (volume_pos _).le (a.pos _ _).le) a.hp.le

include a in
theorem direct_lo : H⁻¹^2 ≤ direct S s X Y := by
  rw [sq]
  exact mul_le_mul (a.low _ _) (a.low _ _) (inv_pos.mpr a.hp).le
    (mul_nonneg (volume_pos _).le (a.pos _ _).le)

omit [Fintype Ω] in
theorem fee_nn (I : Finset (Fin N)) (w : Family Ω N) (u v : Ω) :
    0 ≤ s.fee S.cost I w u v :=
  add_nonneg (S.repels _ _) (sum_nonneg fun _ _ => add_nonneg (S.repels _ _) (S.repels _ _))

theorem panel_nn (I : Finset (Fin N)) (w : Family Ω N) :
    0 ≤ a.panel s X Y I w := mul_nonneg (direct_nn S s X Y)
  (Law.nonneg _ fun _ => Law.nonneg _ fun _ => (Real.exp_pos _).le)

theorem panel_hi (I : Finset (Fin N)) (w : Family Ω N) :
    a.panel s X Y I w ≤ H^2 := by
  unfold panel
  refine (mul_le_of_le_one_right (direct_nn S s X Y) ?_).trans (a.direct_hi s X Y)
  exact (Law.mono _ (fun u => (Law.mono _ (fun v =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (fee_nn (S := S) s I w u v)))).trans_eq
      (Law.const _ 1))).trans_eq (Law.const _ 1)

theorem local_cost (w : Family Ω N) (hw : a.excess w ≤ 1) :
    ((a.free (X s.i) (Y s.i)).avg fun u =>
     (a.free (X s.j) (Y s.j)).avg fun v => s.fee S.cost univ w u v) ≤ 4*H := by
  let p := a.free (X s.i) (Y s.i)
  let q := a.free (X s.j) (Y s.j)
  have h (x y : Site L) :
      (∑ k ∈ s.out, ((a.free x y).avg fun v => S.cost v (w k))) ≤ H + 1 := by
    refine (sum_le_sum fun _ _ => a.pay _ _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => a.nonneg _ _ _).trans ?_
    exact (a.row w x y).trans (by gcongr)
  have hq : (p.avg fun u => q.avg fun v => S.cost u v) ≤ H := by
    apply le_trans _ (p.const H).le
    apply p.mono
    intro u
    simp only [a.sym u]
    exact (a.pay _ _ _).trans (a.cap _ _ _)
  simp only [Switch.fee,inter_univ,Law.add,Law.sum,Law.const,sum_add_distrib]
  exact (add_le_add hq (add_le_add (h _ _) (h _ _))).trans (by linarith [a.large])

theorem panel_lo (w : Family Ω N) (hw : a.excess w ≤ 1) :
    floorWeight H ≤ a.panel s X Y univ w := by
  have h := tangent_two (a.free (X s.i) (Y s.i)) (a.free (X s.j) (Y s.j))
    (s.fee S.cost univ w) (u := 4*H) (k := 0) (c := 0)
    ((a.local_cost s X Y w hw).trans_eq (add_zero _).symm)
  simp only [add_zero,sub_zero,one_mul,Real.exp_zero] at h
  exact mul_le_mul (a.direct_lo _ _ _) h (Real.exp_pos _).le (direct_nn _ _ _ _)

end Control

end Dilute
