module

public import Gas.Spacing

/-!
# Removing all slots with overcrowded microscopic neighborhoods
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A K J M C ε : ℝ}

def excess (X : z.X) (K J A : ℝ) (c : z.Point) :=
  (census (A*z.h) c X).filter (fun i => crowded X (z.spacing K) J (X i))

theorem total_thick (X : z.X) {Q : Finset z.Point} (c : z.Point)
    (hk : 2 ≤ K) (hl : z.spacing K ≤ z.h) (hj : 0 < J)
    (hs : Q ⊆ z.zone A c) (hp : Spaced Q id (z.spacing K))
    (hc : ((census ((A+2)*z.h) c X).card:ℝ) ≤ C*z.loadB) :
    ((coverPoints (z.spacing K) (thick X Q (z.spacing K) J)).card:ℝ) ≤
      16000*C*27*K/J * z.h^3 := by
  let m := z.spacing K
  let T := thick X Q m J
  have he := thick_count X (show Q ⊆ region c (A*z.h) from hs) hp (z.spacing_min hk)
    (hl.trans z.a.fits) J
  have hn : census (A*z.h+2*m) c X ⊆ census ((A+2)*z.h) c X := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [(mem_filter.mp hi).2,show m ≤ z.h from hl]⟩
  have h1 : (T.card:ℝ)*J ≤ (C*z.loadB)*16000 :=
    he.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hn)).trans hc) (by norm_num))
  apply (cover_size (z.spacing_min hk) T).trans
  rw [z.spacing_cubed (by linarith only [hk])]
  have hx := z.a.ρ
  have hv : 0 < K := by linarith only [hk]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hj).mpr h1)
    (show 0 ≤ 27*(K/rho z.L z.N) by positivity)).trans_eq
    (by unfold Seed.loadB cellMass;field_simp)

theorem crowd_point {r : ℝ} (hA : 1 ≤ A) (hk : 2 ≤ K) (hl : z.spacing K ≤ z.h)
    (hj : 0 < J) (hc : 16000*C*27*K/J ≤ M) (hm : 2000*A^3/K ≤ r/2)
    (b : Bool) (c : z.Point)
    (hI : ∀ I ⊆ z.zone (A+1) c, (I.card:ℝ) ≤ M*z.h^3 →
      z.good r (fun w => ((z.tipCount b I w).card:ℝ) ≤ ε*z.loadB)) :
    z.good (r/2) (fun w =>
      ((census ((A+2)*z.h) c (z.tips b w)).card:ℝ) ≤ C*z.loadB →
      ((z.excess (z.tips b w) K J A c).card:ℝ) ≤ ε*z.loadB) := by
  let m := z.spacing K
  have hd := z.spacing_min hk
  obtain ⟨Q,hQ,hp,hcover⟩ := ball_net (z.zone A c) (zero_le_one.trans hd)
  have h1 : (Q.card:ℝ) ≤ r/2*z.loadB := by
    apply le_trans (net_count (c:=c) (r:=A*z.h) hQ hp hd (hl.trans z.a.fits)
      (hl.trans (le_mul_of_one_le_left z.a.hp.le hA)))
    rw [z.spacing_ratio hk]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm z.Jpos.le)
  let P := fun I : Finset z.Point => fun w : z.Paths =>
    ((coverPoints m I).card:ℝ) ≤ M*z.h^3 →
      ((z.tipCount b (coverPoints m I) w).card:ℝ) ≤ ε*z.loadB
  have h2 (I) (hi : I ⊆ Q) : z.good r (P I) := by
    by_cases hv : ((coverPoints m I).card:ℝ) ≤ M*z.h^3
    · have hb : coverPoints m I ⊆ z.zone (A+1) c := by
        intro x hx
        have hh := mem_region.mp (cover_subset (r:=A*z.h) (c:=c) (hi.trans hQ) hx)
        rw [z.in_zone]
        linarith only [hh,show m ≤ z.h from hl]
      simpa only [P,hv,true_implies] using hI _ hb hv
    have ht : (fun w => flag (¬P I w)) = 0 := by ext; simp [P,hv,flag]
    rw [good,weightOf,Stat.onEvent,ht,map_zero]
    exact mul_nonneg z.Zpos.le (Real.exp_pos _).le
  have he := good.powerset Q h2 h1
  apply le_trans _ he
  apply Stat.event_le _ z.positive
  intro w
  apply mt
  intro ha h0
  let X := z.tips b w
  let U := thick X Q m J
  have hv := ha U (filter_subset _ _) ((z.total_thick X c hk hl hj hQ hp h0).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg z.a.hp.le _)))
  apply le_trans _ hv
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  have hi' := mem_filter.mp hi
  have hx := (z.in_zone A c _).mpr (mem_filter.mp hi'.1).2
  exact mem_filter.mpr ⟨mem_univ _,cover_contains X (hcover (X i) hx) hi'.2⟩

end Trial

end Dilute
