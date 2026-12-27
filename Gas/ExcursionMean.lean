module

public import Gas.Deficit

/-!
# The mean maximum for all names, and its control of transpositions on any sample
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}
namespace Ready
variable (u : p.Ready z) (q : Cells z.L)

abbrev allMax (q : Cells z.L) : Score z :=
  fun X T _ π => Route.Top π (rootSet (z:=z) q X T)

theorem all_max (d : ℝ) (hε : 0 < ε) (h : q.Fits D z.h) :
    u.draw q (allMax (z:=z) q) ≤ circle z.totalWing * (ε*z.N) +
      u.draw q (markedMax (z:=z) q) / p.speed + bad p d ε z * z.N := by
  let f := fun v => flag (¬p.Ample d ε z v)
  let g := fun (π : Perm z.N) (X : z.X) (w v : z.Paths) =>
    (left u q w).avg fun T => (right u q v).avg fun U => markedMax (z:=z) q X T U π
  rw [draw_form,draw_form,div_eq_mul_inv]
  apply le_trans (b:=paths z (fun π X w v => ε*z.N + g π X w v * p.speed⁻¹ + f v * z.N))
  · apply paths_mono
    intro π X w v _ _
    unfold g
    rw [← Law.mul,← Law.const (left u q w) (ε*z.N),← Law.add,
      ← Law.const (left u q w) (f v*z.N),← Law.add]
    apply Law.mono
    intro T
    simp only [allMax,Law.const,← div_eq_mul_inv]
    by_cases hv : p.Ample d ε z v
    · exact (hv.read u hε h π _).trans
        (le_add_of_nonneg_right (mul_nonneg (flag_nn _) (Nat.cast_nonneg _)))
    rw [show f v = 1 by simp [f,flag,hv],one_mul]
    have hi : Route.Top π (rootSet (z:=z) q X T) ≤ z.N :=
      (peak_card _ _).trans (by rw [card_univ,Fintype.card_fin])
    exact hi.trans (le_add_of_nonneg_left (add_nonneg
      (mul_nonneg hε.le (Nat.cast_nonneg _))
      (div_nonneg (Law.nonneg _ fun U => Route.peak_nn (dest π (rootSet (z:=z) q X T)) U) p.yield_pos.le)))
  rw [paths_add,paths_add,paths_const,paths_mul,paths_mul]
  have he : paths z (fun _ _ _ v => f v) = bad p d ε z := z.sheet_B f
  rw [he]

theorem average_bound {α : Type} [Fintype α] {f g : α → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, a * |f i| ≤ b * g i) : a * |∑ i, f i| ≤ b * ∑ i, g i := by
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ha).trans
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => h i

theorem sampled (e : Fin k ↪ Fin z.N) (ρ : Perm k) (i j : Fin k) :
    (z.N:ℝ) * |∑ π, twisted z.totalWing π * aggregate e ρ i j π| ≤
      order z.N * Route.price k * (u.draw q (allMax (z:=z) q) + circle z.totalWing) := by
  have hh : u.draw q (fun _ _ _ _ => 1) = circle z.totalWing := by rw [draw_const,mul_one]
  rw [← draw_marginal u q,← hh,← draw_add]
  have hn := Nat.cast_nonneg (α:=ℝ) z.N
  refine average_bound hn fun X => average_bound hn fun T => average_bound hn fun U => ?_
  exact painted (p:=plan (z:=z) q X T U) (u.slice_sym q X T U) e ρ i j

end Ready
end Brush

end Dilute
