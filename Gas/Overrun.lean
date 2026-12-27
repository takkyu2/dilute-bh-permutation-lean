module

public import Gas.Drain
public import Gas.AtCut

/-!
# Total trace of the exceptional cost on the two-window block
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n : ℕ} {D β g t : ℝ}

def badBlock (L N : ℕ) (D : ℝ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n m : ℕ)
    (w : Family (DoubleFilm L n) N) :=
  bad D (inflation D) g t m ((two L hg ht n).start w) ((two L hg ht n).finish w) w

def lossFactor (D : ℝ) := bridgeFactor D * (16 * D)

theorem badBlock_nn (hd : 0 < D) (hg : 0 ≤ g) (ht : 0 ≤ t) (n m : ℕ)
    (w : Family (DoubleFilm L n) N) : 0 ≤ badBlock L N D hg ht n m w :=
  add_nonneg (doubleDrain_nn hd ht _ _ _ _ _) (doubleDrain_nn hd ht _ _ _ _ _)

namespace Span

variable (a : Span L n t D) (r : Regime L N g β D)
  (h : Dominated (micro L N g t ^ (n+n+k)) g β) (m : ℕ)
include h

theorem cut_drain (l : MomentPair n → ℕ) (X : Family (DoubleFilm L n) N → Readings L N n)
    (hf : ∀ s (f : Config L N → ℝ), cut (two L r.repulsive a.pos.le n) (micro L N g t ^ k)
      (fun w => f (X w s)) = station L N g t n k f) :
    cut (two L r.repulsive a.pos.le n) (micro L N g t ^ k)
      (fun w => drain D (inflation D) g t m l (X w)) ≤
        totalMass L N g β * (4*D/side L^m) := by
  simp only [drain,cut_scale,cut_sum,hf]
  have ht := a.pos
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun s _ =>
    station_spill a r h (v := l s*t) (by positivity) m) (half_pos ht).le).trans ?_
  rw [show (t/2 * ∑ _ : MomentPair n, 2 * totalMass L N g β * (4*D / side L^(m+2))) =
    n*t*(2 * totalMass L N g β * (4*D / side L^(m+2))) from grid_const n t _]
  have := a.dp
  have := norm_pos L N g β
  have := side_pos L
  refine (mul_le_mul_of_nonneg_right a.short (by positivity :
    0 ≤ 2 * totalMass L N g β * (4*D / side L^(m+2)))).trans_eq ?_
  rw [pow_add]
  field_simp

theorem cut_bad :
    cut (two L r.repulsive a.pos.le n) (micro L N g t ^ k)
      (badBlock L N D r.repulsive a.pos.le n m) ≤
      totalMass L N g β * (lossFactor D / side L^m) := by
  unfold badBlock bad doubleDrain
  simp only [cut_add,cut_scale]
  have hb := (bridgeFactor_pos a.dp).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (a.cut_drain r h m early moving (cut_first r.repulsive a.pos.le k))
    (a.cut_drain r h m late returning (cut_second r.repulsive a.pos.le k))) hb)
    (mul_le_mul_of_nonneg_left (add_le_add
    (a.cut_drain r h m early (fun w _ => (two L r.repulsive a.pos.le n).start w)
      (fun _ => cut_start r.repulsive a.pos.le k))
    (a.cut_drain r h m late (fun w _ => (two L r.repulsive a.pos.le n).finish w)
      (fun _ => cut_finish r.repulsive a.pos.le k))) hb)).trans_eq ?_
  rw [lossFactor]
  ring

end Span

end Dilute
