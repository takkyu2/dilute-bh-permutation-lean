module

public import Gas.Concatenate

/-!
# Free twisted trace as a product over all cycles including fixed points
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {n j : ℕ} {t : ℝ}

def stringWeight (t : ℝ) (x y : Site L) (X : Config L n) :=
  ∏ i : Fin (n+1), walk L t (@Fin.cons _ (fun _ => Site L) x X i)
    (@Fin.snoc _ (fun _ => Site L) X y i)

theorem string_cons (t : ℝ) (x y z : Site L) (X : Config L n) :
    stringWeight t x y (@Fin.cons _ (fun _ => Site L) z X) =
      walk L t x z * stringWeight t z y X := by
  simp only [stringWeight,← Fin.cons_snoc_eq_snoc_cons]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem string_sum (n : ℕ) (t : ℝ) (x y : Site L) :
    (∑ X : Config L n, stringWeight t x y X) = walk L ((n+1)*t) x y := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_unique]
    simp [stringWeight,Fin.snoc_zero]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Site L)),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,string_cons,← mul_sum,ih]
    rw [Nat.cast_succ,show ((n:ℝ)+1+1)*t=t+(n+1)*t by ring,walk_add,Matrix.mul_apply]

theorem mass_rotate (L : ℕ) (ht : 0 < t) (hj : 0 < j) :
    mass L 0 t (finRotate j) = traceOne L (j*t) := by
  cases j with
  | zero => omega
  | succ n =>
    rw [mass_eq,paths_free ht,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Site L)),
      Fintype.sum_prod_type,← walk_trace,Nat.cast_succ]
    refine sum_congr rfl fun x _ => ?_
    change _ = walk L (((n:ℝ)+1)*t) x x
    rw [← string_sum]
    exact sum_congr rfl fun X _ => by rw [stringWeight,Fin.snoc_eq_cons_rotate];rfl

theorem profile_rotate (hj : 0 < j) : profile (finRotate j) = {j} := by
  match j with
  | 0 => omega
  | 1 => simp [profile_eq,show finRotate 1 = 1 from Subsingleton.elim _ _]
  | n+2 => simp [profile_eq,cycleType_finRotate]

def freeFactor (L : ℕ) (t : ℝ) (M : Shape) :=
  (M.map (fun j : ℕ => traceOne L (j*t))).prod

theorem mass_central (L N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) :
    Central (mass L g β (N := N)) := by
  intro π σ h
  obtain ⟨v,rfl⟩ := isConj_iff.mp h
  exact (mass_conj hg hb v π).symm

theorem free_factor (L : ℕ) (ht : 0 < t) (π : Perm N) :
    mass L 0 t π = freeFactor L t (profile π) := by
  generalize he : profile π = M
  induction M using Multiset.induction_on generalizing N π with
  | empty =>
    have hn := profile_sum π
    rw [he,Multiset.sum_zero] at hn
    subst N
    rw [mass_eq,paths_free ht,Fintype.sum_unique]
    simp [liftAll,tens,freeFactor]
  | cons j M ih =>
    have h : j ::ₘ M ∈ classes N := he ▸ profile_mem π
    have hj := (mem_classes.mp h).1 _ (Multiset.mem_cons_self _ _)
    have hk := class_le h (Multiset.mem_cons_self _ _)
    have hu := class_erase h (Multiset.mem_cons_self _ _)
    rw [Multiset.erase_cons_head] at hu
    obtain ⟨τ,hτ⟩ := representative hu
    let e := slotsOf hk
    have hc : IsConj π (joined e (finRotate j) τ) := by
      rw [profile_conj,profile_joined,he,profile_rotate hj,hτ,Multiset.singleton_add]
    rw [mass_central L N le_rfl ht hc,free_joined e _ _ L ht,mass_rotate L ht hj,ih _ hτ]
    simp [freeFactor]

end Dilute
