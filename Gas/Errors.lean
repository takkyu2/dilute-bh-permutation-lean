module

public import Gas.Expand

/-!
# Quantitative remainder and translated edge factors
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {g r C : ℝ} {p : Law (Config L N)}

def size (L N : ℕ) (g r C : ℝ) := N * (C / volume L * ((1+g)*g*(4*r)))

theorem size_nn (L N : ℕ) (hg : 0 ≤ g) (hr : 0 ≤ r) (hc : 0 ≤ C) :
    0 ≤ size L N g r C := by have := volume_pos L;unfold size;positivity

theorem Local.edge (a : Local p C) (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) (i : Fin N) (e : Dir) (z : Site L) :
    (p.avg fun X => |factor g r (X+Pi.single i z) i e - 1|) ≤ 4*C*size L N g r C := by
  let f := fun x => stepCost g r e (x+z)
  have h (X : Config L N) : factor g r (X+Pi.single i z) i e - 1 =
      above (others i) (fun j => f (X i) (X j)) := by
    rw [factor_eq hg hu,above]
    congr 1
    exact prod_congr rfl fun j hj => by simp [f,others_ne hj]
  simp_rw [h]
  exact (a.small i (others i) (notMem_erase _ _) (f := f)
    (fun x => step_sum hg hr hu e (x+z)) le_rfl hs).1

theorem Local.defect (a : Local p C) (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) (i : Fin N) (e : Dir) :
    (p.avg fun X => |defectTerm g r X i e|) ≤ 2*C*size L N g r C^2 :=
  (a.small i (others i) (notMem_erase _ _) (step_sum hg hr hu e) le_rfl hs).2

theorem abs_avg {Ω : Type} [Fintype Ω] (q : Law Ω) (f : Ω → ℝ) :
    |q.avg f| ≤ q.avg fun x => |f x| := by
  unfold Law.avg
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => by
    rw [abs_mul,abs_of_nonneg (q.nn _)])

theorem Local.payment_error (a : Local p C) (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) :
    |p.avg (payment g r) - p.avg (leading g r)| ≤ N * (12*C*size L N g r C ^ 2) := by
  have h : payment g r = fun X : Config L N => leading g r X - ∑ i, ∑ e, defectTerm g r X i e :=
    funext (payment_eq hg hu)
  rw [h, Law.sub,sub_right_comm,sub_self,zero_sub,abs_neg]
  simp only [Law.sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ =>
      (abs_avg p _).trans (a.defect hg hr hu hs i e))).trans_eq ?_)
  simp only [sum_const,card_univ,dir_size,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Dilute
