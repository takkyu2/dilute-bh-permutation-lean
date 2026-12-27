module

public import Gas.Soft

/-!
# Exponential upper and lower tails from weak-field energy bounds
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


theorem probe_shortage (c : Site L) :
    canonicalProb (N:=N) g β⁻¹
      (fun m => countW (probe h D c) m ≤ (cellMass L N h/D^452)/2) ≤
      Real.exp (-(cellMass L N h/D^466)) := by
  let u := g*rho L N
  have hd := a.d0
  have hu : 0 < u := a.u0
  have he := a.bpos
  have hx := a.probe_softly c
  have ho : 1/D^14 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [a.d_le (by decide : 14 ≠ 0),a.big])
  have ht : 1/D^14 ≤ β*(2*(u/D^10))/2 := by
    field_simp
    unfold u
    linarith only [a.scaled,mul_le_mul_of_nonneg_left (a.grow (by decide : 1 ≤ 4))
      (mul_pos a.warm a.u0).le]
  have hg (x : Site L) :
      2*(1/D^14)^2*fgrad (probe h D c) x + u/D^10*probe h D c x ≤
        2*(u/D^10)*probe h D c x := by
    have hm := mul_le_mul_of_nonneg_left (hx.grad x) (by positivity : 0 ≤ 2*(1/D^14)^2)
    have hc : 2*(1/D^14)^2*16 ≤ 1/D^10 := by
      field_simp
      linarith only [a.d_le (by decide : 18 ≠ 0),a.big]
    change 2*(1/D^14)^2*fgrad _ x ≤ 2*(1/D^14)^2*(16*u*probe h D c x) at hm
    simp only [div_eq_mul_inv] at hm hc ⊢
    linarith only [hm,mul_le_mul_of_nonneg_right hc (mul_nonneg hu.le (hx.nn x))]
  apply (lower_deviation N g a.warm (by positivity) (by positivity) ht (probe h D c)
    hx.nn (hx.oscillation (by positivity) ho) _ hg (by positivity) (a.probe_floor c)).trans_eq
  congr 2
  field_simp

variable {j : ℕ} {p : Landscape L}

theorem soft_gain (hj : j ≤ N) (hj' : 3*N ≤ 4*j) (hp : Soft (g*rho L N) p) :
    let u := g*rho L N
    let w := fun x => -u*p x
    pot (extH j g (0 : Landscape L)) β - pot (extH j g w) β ≤
      u*(D^17*rho L N)*∑ x, p x := by
  intro u w
  have hu : 0 < u := a.u0
  have hw : Weak (g*rho L N) w := fun x => by
    unfold w
    rw [neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hu.le (hp.nn x))]
    exact mul_le_of_le_one_right hu.le (hp.le x)
  have he := field_compare j g a.warm w
  have hc : localMean j g β w p ≤ D^17*rho L N*∑ x, p x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (a.density hj hj' hw x) (hp.nn x))
  have hi : localMean j g β w w = -u*localMean j g β w p := local_scale _ _ _ _ _ _
  linarith only [he,hi,mul_le_mul_of_nonneg_left hc hu.le]

theorem soft_upper (hj : j ≤ N) (hj' : 3*N ≤ 4*j) (hp : Soft (g*rho L N) p) {K : ℝ}
    (hk : 8*(D^17*rho L N)*∑ x, p x ≤ K) :
    canonicalProb (N:=j) g β⁻¹ (fun m => K ≤ countW p m) ≤ Real.exp (-(K/D^2)) := by
  let u := g*rho L N
  let w := fun x => -u*p x
  have hd := a.d0
  have hu : 0 < u := a.u0
  have hr := a.ρ
  have hb := a.warm
  have hs := sum_nonneg (s:=univ) fun x _ => hp.nn x
  have h0 : 0 ≤ K := (by positivity : 0 ≤ 8*(D^17*rho L N)*∑ x, p x).trans hk
  have he : 1/D^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [a.d_le (by decide : 2 ≠ 0),a.big])
  have hc : β * (-(u/2)*(K/2) + pot (extH j g (0 : Landscape L)) β -
      pot (extH j g w) β) + 2*(1/D^2)*K ≤ 0 := by
    have ht : 16*(1/D^2) ≤ β*u := by
      field_simp
      have ht' : 1 ≤ β*u*D := a.scaled
      linarith only [mul_le_mul_of_nonneg_right ht' hd.le,a.big]
    have hh : pot (extH j g (0 : Landscape L)) β - pot (extH j g w) β ≤
        u*(D^17*rho L N)*∑ x, p x := a.soft_gain hj hj' hp
    linarith only [mul_le_mul_of_nonneg_right ht h0,mul_le_mul_of_nonneg_left hh hb.le,
      mul_le_mul_of_nonneg_left hk (mul_pos hb hu).le]
  have hg (x) : 2*(1/D^2)^2*fgrad p x + w x ≤ -(u/2)*p x := by
    have h1 : 2*(1/D^2)^2*16 ≤ 1/2 := by
      field_simp
      linarith only [a.d_le (by decide : 4 ≠ 0),a.big]
    have h2 : fgrad p x ≤ 16*u*p x := hp.grad x
    unfold w
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hu.le (hp.nn x)),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*(1/D^2)^2)]
  apply (upper_deviation j g hb (by positivity) (by positivity) p h0
    (hp.oscillation (by positivity) he) w hg (by positivity) hc).trans_eq
  congr 1
  ring

end Bulk

end Dilute
