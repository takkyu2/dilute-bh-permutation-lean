module

public import Gas.Model
public import BH.Sectors

/-!
# Exact cubic heat kernel in real Fourier coordinates
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

abbrev CircleIndex (L : ℕ) := ZMod (L+3)

theorem side_pos (L : ℕ) : 0 < side L := by unfold side; positivity

theorem vol (L : ℕ) : volume L = side L ^ 3 := by
  simp [volume, BH.Site, Axis, side, ZMod.card]

def plane (p x : Site L) : ℂ := ∏ a, ZMod.stdAddChar (p a * x a)

def wave (p x : Site L) : ℝ := (plane p x).re

def oneE (k : CircleIndex L) : ℝ := 2 - 2 * (ZMod.stdAddChar k).re

def eig (p : Site L) : ℝ := ∑ a, oneE (p a)

theorem plane_norm (p x : Site L) : ‖plane p x‖ = 1 := by
  simp [plane, norm_prod, ZMod.stdAddChar_apply]

theorem wave_abs (p x : Site L) : |wave p x| ≤ 1 := by
  rw [wave, ← plane_norm p x]
  exact Complex.abs_re_le_norm _

@[simp] theorem wave_zero (x : Site L) : wave 0 x = 1 := by simp [wave,plane]

@[simp] theorem wave_origin (p : Site L) : wave p 0 = 1 := by simp [wave,plane]

theorem plane_add (p x y : Site L) : plane p (x+y) = plane p x * plane p y := by
  simp only [plane,Pi.add_apply,mul_add,AddChar.map_add_eq_mul,prod_mul_distrib]

theorem plane_step (p : Site L) (a : Fin 3) :
    plane p (step L a) = ZMod.stdAddChar (p a) := by
  rw [plane, prod_eq_single a]
  · simp [step]
  · intro b _ h
    simp [step,h]
  · simp

theorem plane_neg (p x : Site L) : plane p (-x) = conj (plane p x) := by
  simp [plane,AddChar.map_neg_eq_conj]

theorem wave_step (p x : Site L) (a : Fin 3) :
    wave p (x + step L a) + wave p (x - step L a) =
      (2 - oneE (p a)) * wave p x := by
  rw [sub_eq_add_neg]
  simp only [wave,plane_add,plane_neg,plane_step,Complex.mul_re,
    Complex.conj_re, Complex.conj_im, oneE]
  ring

theorem wave_eigen (p y : Site L) :
    lap L *ᵥ (fun x => wave p (x-y)) = eig p • (fun x => wave p (x-y)) := by
  funext x
  rw [lap_vec, Pi.smul_apply,smul_eq_mul]
  have h (a : Fin 3) : wave p (x + step L a - y) + wave p (x - step L a - y) =
      (2 - oneE (p a)) * wave p (x-y) := by
    rw [show x + step L a - y = x - y + step L a by abel,
      show x - step L a - y = x - y - step L a by abel, wave_step]
  simp_rw [h]
  rw [← sum_mul, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold eig
  push_cast
  ring

theorem wave_sum (x : Site L) : ∑ p, wave p x = if x = 0 then volume L else 0 := by
  have h : ∑ p, plane p x =
      ∏ a, ∑ k : CircleIndex L, ZMod.stdAddChar (k * x a) :=
    (Fintype.prod_sum (fun a k => ZMod.stdAddChar (k * x a))).symm
  by_cases hx : x = 0
  · subst x
    simp [volume, Site, BH.Site]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
  have ha' : x a ≠ 0 := ha
  have hz : ∑ p, plane p x = 0 := by
    rw [h]
    apply prod_eq_zero (mem_univ a)
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ite_eq_right ha', Nat.cast_zero]
  simp only [wave, ← Complex.re_sum, hz, Complex.zero_re, ite_eq_right hx]

theorem wave_heat (p y : Site L) (t : ℝ) :
    walk L t *ᵥ (fun x => wave p (x-y)) = weight (eig p) t • (fun x => wave p (x-y)) := by
  let C : Matrix (Site L) Unit ℝ := Matrix.of fun x _ => wave p (x-y)
  let D : SqR Unit := diagonal fun _ => eig p
  have hd : Dᵀ = D := diagonal_transpose _
  have he : lap L * C = C * D := by
    ext x u
    rw [show D = diagonal (fun _ : Unit => eig p) from rfl,
      Matrix.mul_diagonal, mul_comm]
    exact congrFun (wave_eigen p y) x
  have ht := evolution_intertwine (lap_symm _) hd C he t
  have hh : thermal D t = diagonal (fun _ => weight (eig p) t) := by
    have hu : (1 : SqR Unit)ᵀ * 1 = 1 := by simp
    have ha : D = 1 * diagonal (fun _ => eig p) * (1 : SqR Unit)ᵀ := by simp [D]
    rw [thermal_form hu ha]
    simp
  rw [hh] at ht
  ext x
  have hx := congrFun (congrFun ht x) ()
  rw [mul_diagonal, mul_comm] at hx
  exact hx

theorem walk_fourier (t : ℝ) (x y : Site L) :
    volume L * walk L t x y = ∑ p, weight (eig p) t * wave p (x-y) := by
  have hh (p : Site L) : weight (eig p) t * wave p (x-y) =
      ∑ z, walk L t x z * wave p (z-y) := (congrFun (wave_heat p y t) x).symm
  simp_rw [hh]
  rw [sum_comm]
  simp only [← mul_sum, wave_sum, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq',
    mem_univ,ite_true, mul_comm]

def traceOne (L : ℕ) (t : ℝ) := ∑ p : Site L, weight (eig p) t

theorem walk_diag (t : ℝ) (x : Site L) :
    volume L * walk L t x x = traceOne L t := by
  simp [walk_fourier,traceOne]

theorem walk_trace (L : ℕ) (t : ℝ) : (walk L t).trace = traceOne L t := by
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [Matrix.trace,mul_sum]
  simp only [diag_apply,walk_diag,sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem walk_dev (t : ℝ) (x y : Site L) :
    |volume L * walk L t x y - 1| ≤ traceOne L t - 1 := by
  have h0 : weight (eig (0 : Site L)) t = 1 := by simp [eig, oneE, weight]
  rw [walk_fourier, traceOne, ← add_sum_erase _ _ (mem_univ (0 : Site L)),
    ← add_sum_erase _ (fun p => weight (eig p) t) (mem_univ (0 : Site L)),
    h0, wave_zero, one_mul, add_sub_cancel_left, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun p _ => by
    rw [abs_mul, abs_of_pos (weight_pos _ _)]
    exact mul_le_of_le_one_right (weight_pos _ _).le (wave_abs _ _)

theorem trace_product (L : ℕ) (t : ℝ) :
    traceOne L t = (∑ k : CircleIndex L, weight (oneE k) t)^3 := by
  have hh (p : Site L) : weight (eig p) t = ∏ a, weight (oneE (p a)) t := by
    simp only [weight, eig, mul_sum, Real.exp_sum]
  simp only [traceOne,hh]
  rw [← Fintype.prod_sum (fun _ : Fin 3 => fun k : CircleIndex L => weight (oneE k) t)]
  simp


end Dilute
