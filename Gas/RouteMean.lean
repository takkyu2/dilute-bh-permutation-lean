module

public import Gas.RouteScale
public import Gas.ExcursionMean

/-!
# Vanishing mean of the largest root excursion, uniformly over all labels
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

theorem total_error {W Z n s x y l b : ℝ} (hw : 0 ≤ W) (hn : 0 ≤ n) (hs : 0 < s)
    (h1 : 1 ≤ ε*n) (hl : l ≤ W*(ε*s) + (b+b)) (hy : y ≤ W*(ε*s*n)+l*n)
    (hx : x ≤ W*(ε*n) + y/s + b*n) (hb : b ≤ Z*ε) (hb' : b ≤ Z*(ε*s)) :
    x + W ≤ ε*n*(4*W+3*Z) := by
  have ha : y/s ≤ ε*n*(2*W+2*Z) := by
    rw [div_le_iff₀ hs]
    linarith only [hy,mul_le_mul_of_nonneg_right hl hn,mul_le_mul_of_nonneg_right hb' hn]
  linarith only [hx,ha,mul_le_mul_of_nonneg_right hb hn,mul_le_mul_of_nonneg_left h1 hw]

theorem mean_bound (hε : 0 < ε) (he : 4*ε ≤ coreRate D) (h : q.Fits D z.h)
    (h1 : 1 ≤ ε*z.N) (hb : bad p d ε z ≤ z.Z*ε)
    (hb' : bad p d ε z ≤ z.Z*(ε*p.speed)) (hr : p.risk z q ≤ ε*p.speed)
    {r C : ℝ} (hu : Budget q.n (p.secondRate*z.loadB) (d*z.loadB) r C (ε*p.speed*z.loadB)) :
    u.draw q (allMax (z:=z) q) + circle z.totalWing ≤
      ε*z.N*(4*circle z.totalWing+3*z.Z) := by
  have hw := mass_nn z
  have hl := (u.deficit q d he h).trans
    (add_le_add (mul_le_mul_of_nonneg_left hr hw) le_rfl)
  have hc : volume q.n * (ε*p.speed*z.loadB) ≤ ε*p.speed*z.N := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.count_mass z.a.hp z.N) (mul_pos hε p.yield_pos).le
  have hy := (u.marked_max q hu).trans (add_le_add (mul_le_mul_of_nonneg_left hc hw) le_rfl)
  exact total_error hw (Nat.cast_nonneg _) p.yield_pos h1 hl hy (u.all_max q d hε h) hb hb'

end Ready

open Ready

theorem trial_mean (hd : 0 < D) (hε : 0 < ε) (he : 4*ε ≤ coreRate D) :
    ∀ᶠ z in experiments D, ∃ (p : Brush D) (u : p.Ready z) (q : Cells z.L),
      u.draw q (allMax (z:=z) q) + circle z.totalWing ≤
        ε*z.N*(4*circle z.totalWing+3*z.Z) := by
  obtain ⟨p,d,hp,b,hb,ht⟩ := provision hd hε
  have hv := mul_pos hε p.yield_pos
  filter_upwards [ht,p.ready,Trial.cells hd,small_budget p.second_pos hp hv,p.small_risk hv,
    Trial.exp_small hb (lt_min hε hv),
    (Trial.load_grows D).eventually (eventually_ge_atTop (1/ε))] with z h0 u hq hu hr hx hz
  obtain ⟨q,h⟩ := hq
  obtain ⟨r,C,hm⟩ := hu q h
  refine ⟨p,u,q,u.mean_bound q hε he h ?_ ?_ ?_ (hr q h) hm⟩
  · exact (div_le_iff₀' hε).mp (hz.trans z.a.bn)
  · exact h0.trans (mul_le_mul_of_nonneg_left (hx.trans (min_le_left _ _)) z.Zpos.le)
  exact h0.trans (mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) z.Zpos.le)

theorem trial_bias (hd : 0 < D) (hε : 0 < ε) (he : 4*ε ≤ coreRate D) (k : ℕ) :
    ∀ᶠ z in experiments D, ∀ (e : Fin k ↪ Fin z.N) (ρ : Perm k) (i j : Fin k),
      |∑ π, twisted z.totalWing π * aggregate e ρ i j π| ≤
        order z.N * Route.price k * ε * (4*circle z.totalWing + 3*z.Z) := by
  filter_upwards [trial_mean hd hε he] with z hm
  obtain ⟨p,u,q,h⟩ := hm
  intro e ρ i j
  have hp : 0 ≤ Route.price k := by unfold Route.price;positivity
  have hh := (u.sampled q e ρ i j).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (order_pos _).le hp))
  apply le_of_mul_le_mul_left _ z.a.count
  exact hh.trans_eq (by ring)

end Brush

end Dilute
