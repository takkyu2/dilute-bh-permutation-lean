module

public import Gas.Span

/-!
# A free bridge against one fixed external trajectory
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n : ℕ} {D g t : ℝ}

namespace Span

variable (a : Span L n t D) (hg : 0 ≤ g)

theorem first (x y z : Site L) (s : MomentPair n) :
    ((a.bridge hg).free x y).avg (fun u => sameSite (readAt L s u.1) z) ≤
      bridgeFactor D * walk L (instant s * t) x z := by
  let T := slice L hg a.pos.le n
  have he : (two L hg a.pos.le n).single (fun u => sameSite (readAt L s u.1) z) =
      (walk L (instant s*t) * diagonal (fun u => sameSite u z) *
       walk L ((n-instant s:ℕ)*t + n*t)) := by
    have hh := T.link_single T (fun u => sameSite (readAt L s u) z) (fun _ => 1)
    simp only [mul_one,T] at hh
    rw [two,hh,tip_read hg a.pos.le s (fun u => sameSite u z),slice_single,Matrix.mul_assoc
      (_ * _), ← walk_add]
  rw [Bridge.free_avg,he,marked_site,div_le_iff₀ ((a.bridge hg).pos x y),
    a.one,walk_symm _ z y,walk_symm _ x y,mul_assoc, mul_left_comm (bridgeFactor D:ℝ)]
  have ht := a.pos
  refine mul_le_mul_of_nonneg_left ?_ (walk_nonneg (by positivity) _ _)
  have hs : window L D ≤ ((n-instant s:ℕ):ℝ)*t+n*t := by
    rw [a.width]; exact le_add_of_nonneg_left (by positivity)
  exact a.ratio y x z hs

theorem second (x y z : Site L) (s : MomentPair n) :
    ((a.bridge hg).free x y).avg (fun u => sameSite (readAt L s u.2) z) ≤
      bridgeFactor D * walk L ((n-instant s:ℕ) * t) y z := by
  let T := slice L hg a.pos.le n
  have he : (two L hg a.pos.le n).single (fun u => sameSite (readAt L s u.2) z) =
      (walk L (n*t + instant s*t) * diagonal (fun u => sameSite u z) *
       walk L ((n-instant s:ℕ)*t)) := by
    have hh := T.link_single T (fun _ => 1) (fun u => sameSite (readAt L s u) z)
    simp only [one_mul,T] at hh
    rw [two,hh,tip_read hg a.pos.le s (fun u => sameSite u z),slice_single,← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← walk_add]
  rw [Bridge.free_avg,he,marked_site,div_le_iff₀ ((a.bridge hg).pos x y),
    a.one,walk_symm _ z y, mul_comm _ (walk L _ y z), mul_assoc, mul_left_comm (bridgeFactor D:ℝ)]
  have ht := a.pos
  refine mul_le_mul_of_nonneg_left ?_ (walk_nonneg (by positivity) _ _)
  have hs : window L D ≤ n*t+instant s*t := by
    rw [a.width]; exact le_add_of_nonneg_right (by positivity)
  exact a.ratio x y z hs

end Span

def levy (D g t : ℝ) (x y : Site L) (u : DoubleFilm L n) : ℝ :=
  bridgeFactor D * g * (earlyCharge t x u.1 + lateCharge t y u.2)

theorem levy_nn (hd : 0 < D) (hg : 0 ≤ g) (ht : 0 ≤ t) (x y : Site L) (u : DoubleFilm L n) :
    0 ≤ levy D g t x y u := by
  have := bridgeFactor_pos hd
  apply mul_nonneg (by positivity)
  exact add_nonneg (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => walk_nonneg (by positivity) _ _))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => walk_nonneg (by positivity) _ _))

theorem Span.levy_cap (a : Span L n t D) (hg : 0 ≤ g) (x y : Site L) (u : DoubleFilm L n) :
    levy D g t x y u ≤ (2*bridgeFactor D) * g := by
  have h1 : earlyCharge t x u.1 ≤ green n t x x := by
    apply mul_le_mul_of_nonneg_left _ (half_pos a.pos).le
    exact sum_le_sum fun _ _ => walk_top _ _ _
  have h2 : lateCharge t y u.2 ≤ green n t y y := by
    rw [green, ← reflected_quadrature (fun k => walk L (k*t) y y)]
    apply mul_le_mul_of_nonneg_left _ (half_pos a.pos).le
    exact sum_le_sum fun _ _ => walk_top _ _ _
  have := bridgeFactor_pos a.dp
  rw [levy]
  have he := add_le_add (h1.trans (a.green_bound _ _)) (h2.trans (a.green_bound _ _))
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ bridgeFactor D * g by positivity)).trans_eq (by ring)

theorem Span.levy_le (a : Span L n t D) (hg : 0 ≤ g) (x y : Site L) (w : DoubleFilm L n) :
    ((a.bridge hg).free x y).avg (fun u => (two L hg a.pos.le n).cost u w) ≤
      levy D g t x y w := by
  have ht := a.pos
  simp only [two,Segment.link,fee_sum,Law.add,Law.sum,Law.smul]
  refine (add_le_add (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (a.first hg x y (readAt L s w.1) s) (by positivity)) (sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (a.second hg x y (readAt L s w.2) s) (by positivity))).trans_eq ?_
  simp only [levy,earlyCharge,lateCharge,← mul_sum]
  ring

end Dilute
