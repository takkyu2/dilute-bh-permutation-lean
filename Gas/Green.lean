module

public import Gas.Frequency
public import BH.PathTrace

/-!
# Time-grid Green functions and the massive resolvent

The bounds apply directly to the trapezoidal contact costs. In particular
a near-end tick includes its correct half-weight even at time zero.

-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

theorem inv_squares (n : ℕ) : (∑ j ∈ range n, 1 / ((j:ℝ)+1)^2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,zero_add,one_pow,div_one]
    linarith only [inverse_squares (show (0:ℝ)<1 by norm_num) n]

theorem by_shell (L : ℕ) (f : Site L → ℝ) (h : ℕ → ℝ) (hp : ∀ j, 0 ≤ h j)
    (hb : ∀ j p, shell p = j+1 → f p ≤ h j) :
    ∑ p, f p ≤ f 0 + ∑ j ∈ range ((L+3)/2), 26 * ((j:ℝ)+1)^2 * h j := by
  rw [by_level shell _ shell_le]
  simp only [shell_eq_zero,sum_filter,sum_ite_eq',mem_univ,ite_true]
  gcongr with j hj
  rw [← sum_filter]
  apply (sum_le_sum fun p hp => hb j p (mem_filter.mp hp).2).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_count L j) (hp _)

theorem inv_sum (L : ℕ) : (∑ p : Site L, (eig p)⁻¹) ≤ 13/16 * volume L := by
  have hs := side_pos L
  let h (j : ℕ) := side L^2 / (16 * ((j:ℝ)+1)^2)
  have hh : ∀ j, 0 ≤ h j := fun _ => by unfold h; positivity
  have ht (j : ℕ) (p : Site L) (hp : shell p = j+1) : (eig p)⁻¹ ≤ h j := by
    have hx := shell_lower p
    rw [hp, Nat.cast_succ] at hx
    rw [← one_div]
    apply (one_div_le_one_div_of_le (by positivity) hx).trans_eq
    rw [one_div,inv_div]
  have ha := by_shell L _ h hh ht
  have he (j : ℕ) : 26 * ((j:ℝ)+1)^2 * h j = 26/16 * side L ^ 2 := by
    unfold h; field_simp
  simp only [he,eig_zero,_root_.inv_zero,zero_add,sum_const,card_range,nsmul_eq_mul] at ha
  apply ha.trans
  have hk : ((↑((L+3)/2:ℕ)):ℝ) * 2 ≤ side L := by
    unfold side
    exact_mod_cast Nat.div_mul_le_self (L+3) 2
  rw [vol]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (side L))]

theorem inv_sq_sum (L : ℕ) : (∑ p : Site L, (eig p)⁻¹ ^ 2) ≤ 13/64 * side L^4 := by
  have hs := side_pos L
  let h (j : ℕ) := (side L^2 / (16 * ((j:ℝ)+1)^2))^2
  have hh : ∀ j, 0 ≤ h j := fun _ => sq_nonneg _
  have ht (j : ℕ) (p : Site L) (hp : shell p = j+1) : (eig p)⁻¹^2 ≤ h j := by
    have hx := shell_lower p
    rw [hp, Nat.cast_succ] at hx
    unfold h
    apply pow_le_pow_left₀ (inv_nonneg.mpr (eig_nn _))
    rw [← one_div]
    apply (one_div_le_one_div_of_le (by positivity) hx).trans_eq
    rw [one_div,inv_div]
  have ha := by_shell L _ h hh ht
  have he (j : ℕ) : 26 * ((j:ℝ)+1)^2 * h j =
      26/256 * side L ^ 4 * (1 / ((j:ℝ)+1)^2) := by
    unfold h
    field_simp
    ring
  simp only [he,eig_zero,_root_.inv_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_add,← mul_sum] at ha
  apply ha.trans
  linarith only [mul_le_mul_of_nonneg_left (inv_squares ((L+3)/2))
    (show 0 ≤ 26/256 * side L^4 by positivity)]

variable {n : ℕ} {t : ℝ}

def green (n : ℕ) (t : ℝ) (x y : Site L) : ℝ :=
  t/2 * ∑ i : MomentPair n, walk L (instant i * t) x y

def symbol (n : ℕ) (t e : ℝ) : ℝ :=
  t/2 * ∑ i : MomentPair n, weight e (instant i * t)

theorem green_nn (n : ℕ) (ht : 0 ≤ t) (x y : Site L) : 0 ≤ green n t x y :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => walk_nonneg (by positivity) _ _)

theorem green_fourier (n : ℕ) (t : ℝ) (x y : Site L) :
    volume L * green n t x y = ∑ p : Site L, symbol n t (eig p) * wave p (x-y) := by
  rw [green,mul_left_comm]
  conv_lhs => rhs; rw [mul_sum]
  simp_rw [walk_fourier]
  rw [sum_comm]
  simp only [symbol,mul_sum,sum_mul,mul_assoc]

theorem sym_pos (n : ℕ) (ht : 0 ≤ t) (e : ℝ) : 0 ≤ symbol n t e :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (weight_pos _ _).le)

theorem sym_zero (n : ℕ) (t : ℝ) : symbol n t 0 = n*t := by
  simp [symbol,weight,MomentPair]
  ring

theorem weight_zero (e : ℝ) : weight e 0 = 1 := by simp [weight]

theorem sym_le (n : ℕ) (ht : 0 ≤ t) {e : ℝ} (he : 0 < e) : symbol n t e ≤ e⁻¹ + t := by
  let f (i : ℕ) := weight e (i*t)
  have hf : Antitone f := fun _ _ h => weight_anti he.le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht)
  have ha (k : ℕ) : f k = f (k+1) * Real.exp (t*e) := by
    simp only [f,weight,← Real.exp_add,Nat.cast_succ]
    congr 1
    ring
  have h (k : ℕ) : t * f k ≤ (e⁻¹+t)* (f k - f (k+1)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*e))
      (show 0 ≤ f (k+1) from (weight_pos _ _).le)
    rw [← ha] at hh
    field_simp
    linarith
  unfold symbol
  refine (mul_le_mul_of_nonneg_left (mesh_quadrature f hf) (by positivity : 0 ≤ t/2)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Fin.sum_univ_eq_sum_range, mul_sum]
  apply (sum_le_sum fun i _ => h i).trans
  rw [← mul_sum,sum_range_sub' f,show f 0 = 1 by simp [f,weight]]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (weight_pos _ _).le)


structure Half (L n : ℕ) (t : ℝ) : Prop where
  large : 16 ≤ side L
  pos : 0 < t
  fine : t ≤ 1/16
  span : n * t = side L ^ 2 / 2

def damp (L : ℕ) := (side L ^ 2)⁻¹

theorem damp_pos (L : ℕ) : 0 < damp L := by
  have := side_pos L; unfold damp; positivity

def resolvent (n : ℕ) (t : ℝ) (x y : Site L) :=
  (∑ p : Site L, symbol n t (eig p) / (damp L + eig p) * wave p (x-y)) / volume L

theorem zero_in_sum (L : ℕ) (r : ℝ) :
    (∑ p : Site L, if p = 0 then r else 0) = r := by simp

theorem Half.green_le (a : Half L n t) (x y : Site L) : green n t x y ≤ 1 := by
  have h (p : Site L) : symbol n t (eig p) * wave p (x-y) ≤
      (if p = 0 then side L ^ 2/2 else 0) + (eig p)⁻¹ + t := by
    apply (mul_le_of_le_one_right (sym_pos n a.pos.le _) (le_trans (le_abs_self _)
      (wave_abs p (x-y)))).trans
    by_cases hp : p = 0
    · subst p; simp [sym_zero,a.span,a.pos.le]
    rw [ite_eq_right hp,zero_add]
    exact sym_le _ a.pos.le (eig_pos hp)
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [green_fourier,mul_one]
  apply (sum_le_sum (s := univ) fun p _ => h p).trans
  rw [sum_add_distrib,sum_add_distrib,zero_in_sum,sum_const,card_univ,nsmul_eq_mul]
  change _ + volume L * t ≤ _
  have hh : side L^2 * 16 ≤ volume L := by
    rw [vol,pow_succ]
    exact mul_le_mul_of_nonneg_left a.large (sq_nonneg _)
  linarith only [hh, inv_sum L, mul_le_mul_of_nonneg_left a.fine (volume_pos L).le,volume_pos L]

theorem Half.resolvent_dev (a : Half L n t) (x y : Site L) :
    |resolvent n t x y - side L / 2| ≤ side L / 4 := by
  let u (p : Site L) := symbol n t (eig p) / (damp L + eig p) * wave p (x-y)
  let z (p : Site L) := if p = 0 then side L^4 / 2 else 0
  have hs := side_pos L
  have hd := damp_pos L
  have hu (p : Site L) : |u p - z p| ≤ (eig p)⁻¹^2 + t * (eig p)⁻¹ := by
    by_cases hp : p = 0
    · subst p
      simp only [u,z,eig_zero,sym_zero,a.span,add_zero,wave_zero,mul_one,ite_true,damp,
        div_inv_eq_mul,_root_.inv_zero,mul_zero]
      rw [show side L ^ 2 / 2 * side L ^ 2 = side L ^ 4 / 2 by ring, sub_self, abs_zero]
      exact sq_nonneg _
    have he := eig_pos hp
    unfold u z
    rw [ite_eq_right hp,sub_zero,abs_mul,abs_of_nonneg (div_nonneg
      (sym_pos _ a.pos.le _) (by positivity))]
    apply (mul_le_of_le_one_right (div_nonneg (sym_pos _ a.pos.le _) (by positivity))
      (wave_abs _ _)).trans
    apply (div_le_div_of_nonneg_right (sym_le n a.pos.le he) (add_nonneg hd.le he.le)).trans
    apply (div_le_div_of_nonneg_left (add_nonneg (inv_nonneg.mpr he.le) a.pos.le)
      he (le_add_of_nonneg_left hd.le)).trans_eq
    rw [div_eq_mul_inv]; ring
  have hz : ∑ p, z p = side L / 2 * volume L := by
    rw [show (∑ p,z p) = _ from zero_in_sum L (side L^4/2),vol]; ring
  change |(∑ p,u p) / volume L - side L / 2| ≤ _
  rw [div_sub' (volume_pos L).ne',mul_comm (volume L),← hz,abs_div,abs_of_pos (volume_pos _),
    div_le_iff₀ (volume_pos _),← sum_sub_distrib]
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => hu p)).trans
  rw [sum_add_distrib, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (inv_sum L) a.pos.le
  have h2 := mul_le_mul_of_nonneg_right a.fine (show 0 ≤ 13/16 * volume L by
    have := volume_pos L; positivity)
  have h3 := mul_le_mul_of_nonneg_right a.large (volume_pos L).le
  rw [vol] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,inv_sq_sum L, pow_pos hs 3]

theorem Half.resolvent_pos (a : Half L n t) (x y : Site L) :
    0 < resolvent n t x y := by
  linarith only [(abs_le.mp (a.resolvent_dev x y)).1,side_pos L]

theorem Half.resolvent_le (a : Half L n t) (x y : Site L) :
    resolvent n t x y ≤ 3/4 * side L := by
  linarith only [(abs_le.mp (a.resolvent_dev x y)).2]

theorem resolvent_eq (n : ℕ) (t : ℝ) (x y : Site L) :
    damp L * resolvent n t x y + (lap L *ᵥ (fun u => resolvent n t u y)) x = green n t x y := by
  have hd := damp_pos L
  have hv := volume_pos L
  apply mul_left_cancel₀ hv.ne'
  rw [green_fourier, resolvent, mulVec, dotProduct]
  simp only [resolvent,← mul_div_assoc, ← sum_div, ← add_div, mul_div_cancel₀ _ hv.ne']
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have he := eig_nn p
  have h := congrFun (wave_eigen p y) x
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp_rw [mul_left_comm (lap L x _) (symbol n t (eig p) / _)]
  rw [← mul_sum, h]
  field_simp

end Dilute
