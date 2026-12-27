module

public import Gas.Switch
public import Gas.Overrun

/-!
# Uniform data for resampling two paths, realized by the Bose gas
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ}

structure Control (S : Segment L Ω) (N : ℕ) (H : ℝ) extends Bridge S where
  large : 2 ≤ H
  sym : ∀ u v, S.cost u v = S.cost v u
  low : ∀ x y, H⁻¹ ≤ volume L * S.single (fun _ => 1) x y
  high : ∀ x y, volume L * S.single (fun _ => 1) x y ≤ H
  toll : Site L → Site L → Ω → ℝ
  excess : Family Ω N → ℝ
  nn : ∀ w, 0 ≤ excess w
  nonneg : ∀ x y u, 0 ≤ toll x y u
  cross : ∀ x y z t u, toll x y u + toll z t u = toll x t u + toll z y u
  pay : ∀ x y u, ((toBridge.free x y).avg fun v => S.cost v u) ≤ toll x y u
  cap : ∀ x y u, toll x y u ≤ H
  row : ∀ (w : Family Ω N) x y, (∑ i, toll x y (w i)) ≤ H + excess w
  col : ∀ (w : Family Ω N) u,
    (∑ i, toll (S.src (w i)) (S.dst (w i)) u) ≤ H + excess w

theorem Control.hp (a : Control S N H) : 0 < H := lt_of_lt_of_le zero_lt_two a.large

def ceiling (D : ℝ) (m : ℕ) := max 2 (max (heatFloor D)⁻¹ (max ((6*D)^3)
  (max (2*bridgeFactor D*D) (rowCap D (inflation D) m))))

theorem ceiling_ge (D : ℝ) (m : ℕ) : 2 ≤ ceiling D m := le_max_left _ _

variable {D g β t : ℝ} {n : ℕ}

def Span.control (a : Span L n t D) (r : Regime L N g β D) (m : ℕ) :
    Control (two L r.repulsive a.pos.le n) N (ceiling D m) where
  toBridge := a.bridge r.repulsive
  large := ceiling_ge D m
  sym := two_symm L r.repulsive a.pos.le n
  low x y := by
    have h := (a.bounds r.repulsive x y).1
    rw [div_le_iff₀ (volume_pos L),mul_comm] at h
    exact le_trans (by
      rw [← inv_le_inv₀ (heatFloor_pos D)
        (inv_pos.mpr (lt_of_lt_of_le zero_lt_two (ceiling_ge D m))),inv_inv]
      exact le_max_of_le_right (le_max_left _ _)) h
  high x y := by
    have h := (a.bounds r.repulsive x y).2
    rw [le_div_iff₀ (volume_pos L),mul_comm] at h
    exact h.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  toll := levy D g t
  excess := badBlock L N D r.repulsive a.pos.le n m
  nn := badBlock_nn a.dp r.repulsive a.pos.le n m
  nonneg := levy_nn a.dp r.repulsive a.pos.le
  cross _ _ _ _ _ := by simp only [levy];ring
  pay := a.levy_le r.repulsive
  cap x y u := (a.levy_cap r.repulsive x y u).trans
    ((mul_le_mul_of_nonneg_left r.coupling
      (mul_nonneg zero_le_two (bridgeFactor_pos a.dp).le)).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  row w x y := (a.row (zero_le_one.trans (r.localLaw a.large).one) g m _ _ w x y).trans
    (add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_right _ _)))) _)
  col w u := (a.column (zero_le_one.trans (r.localLaw a.large).one) g m
      ((two L r.repulsive a.pos.le n).start w) ((two L r.repulsive a.pos.le n).finish w) w u).trans
    (add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_right _ _)))) _)

end Dilute
