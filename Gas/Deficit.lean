module

public import Gas.Draw

/-!
# Exceptional marks and the mean of the marked maximum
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

abbrev bad (p : Brush D) (d ε : ℝ) (z : Trial D) := z.weightOf (fun w => ¬p.Ample d ε z w)
abbrev lossFlag (p : Brush D) (d : ℝ) (z : Trial D) (q : Cells z.L) : Score z :=
  fun X T U _ => flag (p.failure d z q X T U)

theorem deficit (d : ℝ) (hε : 4*ε ≤ coreRate D) (h : q.Fits D z.h) :
    u.draw q (lossFlag p d z q) ≤
      circle z.totalWing * p.risk z q + (bad p d ε z + bad p d ε z) := by
  let f := fun w => flag (¬ p.Ample d ε z w)
  rw [draw_form]
  apply le_trans (b:=paths z (fun _ _ w v => p.risk z q + (f w + f v)))
  · apply paths_mono
    intro π X w v h1 h2
    have hb : (left u q w).avg (fun T => (right u q v).avg (fun U =>
        lossFlag p d z q X T U π)) ≤ 1 := by
      apply le_trans (Law.mono _ (k:=fun _ => 1) fun T => ?_) (Law.const _ _).le
      exact le_trans (Law.mono _ (k:=fun _ => 1) fun _ => flag_le _) (Law.const _ _).le
    by_cases hw : p.Ample d ε z w
    · by_cases hv : p.Ample d ε z v
      · rw [h1]
        exact (hw.loaded hv u (h1.symm.trans h2) hε h).trans
          (le_add_of_nonneg_right (add_nonneg (flag_nn _) (flag_nn _)))
      have he : f v = 1 := by simp [f,flag,hv]
      rw [he]
      exact hb.trans ((le_add_of_nonneg_left (flag_nn _)).trans
        (le_add_of_nonneg_left (p.risk_nn _ _)))
    have he : f w = 1 := by simp [f,flag,hw]
    rw [he]
    exact hb.trans ((le_add_of_nonneg_right (flag_nn _)).trans
      (le_add_of_nonneg_left (p.risk_nn _ _)))
  rw [paths_add,paths_const,paths_add]
  exact le_of_eq (by rw [paths,paths,z.sheet_A f,z.sheet_B f];rfl)

abbrev rootSet (q : Cells z.L) (X : z.X) (T : TagSet z) :=
  (plan (z:=z) q X T ∅).outside

abbrev markedMax (q : Cells z.L) : Score z :=
  fun X T U π => Route.peak (dest π (rootSet (z:=z) q X T)) U

theorem draw_const (c : ℝ) : u.draw q (fun _ _ _ _ => c) = circle z.totalWing * c := by
  rw [draw_marginal (f:=fun _ => c),← sum_mul,circle]

theorem draw_add (f g : Score z) :
    u.draw q (fun X T U π => f X T U π + g X T U π) = u.draw q f + u.draw q g := by
  simp only [draw,mul_add,sum_add_distrib]

theorem draw_mul (f : Score z) (r : ℝ) :
    u.draw q (fun X T U π => f X T U π * r) = u.draw q f * r := by
  simp only [draw,sum_mul,mul_assoc]

theorem marked_max {r C t : ℝ}
    (b : Budget q.n (p.secondRate*z.loadB) (d*z.loadB) r C t) :
    u.draw q (markedMax (z:=z) q) ≤ circle z.totalWing * (volume q.n*t) +
      u.draw q (lossFlag p d z q) * z.N := by
  rw [← draw_const u q,← draw_mul,← draw_add]
  refine sum_le_sum fun X _ => sum_le_sum fun T _ => sum_le_sum fun U _ => ?_
  have ha := u.slice_sym q X T U
  by_cases hl : p.failure d z q X T U
  · refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (ha.nn π)
    change _ ≤ volume q.n * t + flag (p.failure d z q X T U) * z.N
    rw [flag,ite_eq_left hl,one_mul]
    exact (peak_card _ _).trans ((Nat.cast_le.mpr (card_finset_fin_le U)).trans
      (le_add_of_nonneg_left (mul_nonneg (volume_pos _).le b.tp.le)))
  have hh : (plan (z:=z) q X T U).Loaded (p.secondRate*z.loadB) (d*z.loadB) := not_not.mp hl
  simp only [lossFlag,flag,hl,ite_false,zero_mul,add_zero,← sum_mul]
  exact hh.peak ha b

end Ready
end Brush

end Dilute
