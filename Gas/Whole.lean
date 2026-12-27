module

public import BH.Insertion
public import Gas.Fourier

/-!
# Inserting the global constant mode
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g β : ℝ}

theorem cube_all (L : ℕ) : cube L (L+3) = univ := by
  ext x
  simp [cube,ZMod.val_lt]

theorem sweep_all (F : Site L → Site L → ℝ) :
    sweep (L+3) F = volume L * ∑ x, ∑ y, F x y := by
  rw [sweep_translate,cube_all]
  have he (a : Site L) : (∑ x, ∑ y, F (x+a) (y+a)) = ∑ x, ∑ y, F x y := by
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => rfl
  simp only [he,sum_const,card_univ,nsmul_eq_mul,volume]

theorem edge_all (R : Orb L) (y : Site L) : ∑ x, edgeValue R x y = 0 := by
  have h1 (z : Site L) : ∑ x, R (x+z) y = ∑ x, R x y :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
  simp only [edgeValue,sum_sub_distrib,← mul_sum]
  simp only [sub_eq_add_neg]
  rw [sum_comm (t := (univ : Finset Axis))]
  simp only [sum_add_distrib,h1,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem moment_all (L N : ℕ) (g β : ℝ) :
    (∑ x : Site L, ∑ y, moment N g β 0 x y) = (N:ℝ)^2 := by
  simp only [moment,testAvg_diag]
  simp_rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset (Fock L N)))]
  simp only [← mul_sum,← Nat.cast_sum,occupation_sum]
  simp_rw [← sum_mul,← Nat.cast_sum,occupation_sum]
  rw [← sum_mul]
  change (Gibbs (extH N g (0 : Landscape L)) β).trace * _ = _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul,sq]

theorem whole_cost (hN : 0 < N) (hg : 0 ≤ g) (hb : 0 ≤ β) :
    sweep (L+3) (oneCost N g β (0 : Landscape L)) ≤
      volume L * (g * ((volume L * (2 * testAvg g β 0 (@pairs L N)) + N^2) / 2 + 2*N)) := by
  cases N with
  | zero => omega
  | succ N =>
    rw [sweep_all]
    apply mul_le_mul_of_nonneg_left _ (volume_pos _).le
    refine (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
      oneCost_bound N hg hb (0 : Landscape L) (d := 0) (fun _ => le_rfl) x y).trans_eq ?_
    simp only [zero_mul,add_zero,sum_add_distrib,← mul_sum,← sum_div,
      sum_const,card_univ,nsmul_eq_mul,contactMean_sum,moment_all]
    rw [sum_comm (f := fun x y => edgeValue _ x y)]
    have h (x : Site L) :
        (∑ y, 2 * sameSite y x * occupationMean (N+1) g β 0 x) =
        2 * occupationMean (N+1) g β 0 x := by
      rw [← sum_mul, ← mul_sum]
      simp [sameSite]
    simp only [edge_all,sum_const_zero,zero_add,h,← mul_sum,occupationMean_sum,volume]

end Dilute
