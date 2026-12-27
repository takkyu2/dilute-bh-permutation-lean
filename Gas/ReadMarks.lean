module

public import Gas.Reserve
public import Gas.SampleBias

/-!
# Recovering unmarked excursions from the second, conditionally independent marking
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute



open Trial Marks Route

namespace Marks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι} {p : Law (Finset ι)} {s : ℝ}

omit [DecidableEq ι] in
theorem Thick.mean (h : Thick p s I) : s*I.card ≤ p.avg (hits I) := by
  have he := p.mono (f:=fun T => s*I.card - hits I T + 1)
    (k:=fun T => Real.exp (s*I.card) * Real.exp (-hits I T)) (fun T => by
      rw [← Real.exp_add,← sub_eq_add_neg];exact Real.add_one_le_exp _)
  rw [Law.add,Law.sub,Law.const,Law.const,Law.smul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at hh
  linarith only [hh]

theorem recover {β : Type} [Fintype β] [Nonempty β] {ε : ℝ} (hs : 0 < s)
    (h : ∀ J ⊆ I, Thick p s J) (he : ((univ \ I).card:ℝ) ≤ ε)
    (f : ι → β) : Route.peak f univ ≤ ε + p.avg (fun T => Route.peak f T) / s := by
  apply peak_le
  intro z
  let J := I.filter fun i => f i = z
  have hj : J ⊆ I := filter_subset _ _
  have hh : (J.card:ℝ) ≤ p.avg (fun T => Route.peak f T) / s := by
    rw [le_div_iff₀' hs]
    apply (h J hj).mean.trans
    apply Law.mono
    intro T
    apply le_trans _ (to_peak f T z)
    rw [hits_card,Route.count,sum_flag,Nat.cast_le]
    apply card_le_card
    exact fun _ hi => mem_filter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp (mem_inter.mp hi).1).2⟩
  rw [Route.count,← sum_sdiff (subset_univ I)]
  apply add_le_add _ (le_trans (b:=(J.card:ℝ)) (by rw [sum_flag]) hh)
  exact (sum_le_sum (fun _ _ => flag_le _)).trans (by rw [sum_const,nsmul_eq_mul,mul_one];exact he)

end Marks

namespace Brush
variable {D ε d : ℝ} {p : Brush D} {z : Trial D} {w : z.Paths} {q : Cells z.L}

theorem Ample.read (b : p.Ample d ε z w) (a : p.Ready z) (hε : 0 < ε)
    (h : q.Fits D z.h) (π : Perm z.N) (S : Finset (Fin z.N)) :
    Route.Top π S ≤ ε*z.N + (a.marks (q.cen ∘ q.y) w).avg
      (fun U => Route.peak (dest π S) U) / p.speed :=
  recover p.yield_pos (fun _ hJ => a.thick _ _ (fun i hi =>
    (p.available_iff _ _ _ i).mp (hJ hi))) (b.global_bound hε.le h) _

end Brush

end Dilute
