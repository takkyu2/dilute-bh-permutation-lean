module

public import Gas.RankOne

/-!
# Energy estimate on the original slots, including unmarked singleton vertices
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {π : Equiv.Perm α} {S K T : Finset α} {i j : α}

def energy (π : Equiv.Perm α) (u : α → ℝ) := ∑ i, (u i - u (π i))^2

theorem edge_bound (x y : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (x-y)^2 ≤ 2 * (x^2 + y^2 - 2*x*(q*y)) := by
  linarith only [mul_nonneg hq.1 (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hq.2) (sq_nonneg (x+y))]

variable (c : α → V) (D : Finset α)
def extend (y : V → ℝ) (i : α) := if i ∈ D then y (c i) else 0

omit [Fintype V] in
theorem flatten (π : Equiv.Perm α) (q : V → ℝ) (u : α → ℝ) (b : V → ℝ)
    (h : killed c D π q *ᵥ u = extend c D b) :
    u = extend c D (fun v => b v - q v * (averageRow c D π v ⬝ᵥ u)) := by
  ext i
  have he := congrFun h i
  have hi : eye i ⬝ᵥ u = u i := congrFun (one_mulVec u) i
  by_cases e : i ∈ D
  · change (killed c D π q *ᵥ u) i = extend c D b i at he
    rw [mulVec,killed,pick_apply,ite_eq_left e,Pi.add_apply,add_dotProduct,smul_dotProduct,
      smul_eq_mul,hi,extend,ite_eq_left e] at he
    rw [extend,ite_eq_left e]
    linarith only [he]
  simpa only [mulVec,killed,pick_apply,e,ite_false,hi,extend] using he

omit [Fintype V] in
theorem row_total (π : Equiv.Perm α) (v : V) (u : α → ℝ) :
    ((pool c D v).card:ℝ) * (averageRow c D π v ⬝ᵥ u) =
      ∑ i ∈ pool c D v, -u (π i) := by
  by_cases h : pool c D v = ∅
  · simp [h]
  have hp : ((pool c D v).card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  have he (j : α) : shift π j ⬝ᵥ u = -u (π j) := by
    rw [shift,neg_dotProduct]
    exact congrArg Neg.neg (congrFun (one_mulVec u) (π j))
  rw [averageRow,smul_dotProduct,smul_eq_mul,mul_inv_cancel_left₀ hp]
  simp only [sum_dotProduct,he]

omit [Fintype α] [DecidableEq α] in
theorem pool_sum (f : α → ℝ) :
    ∑ v, ∑ i ∈ pool c D v, f i = ∑ i ∈ D, f i :=
  sum_fiberwise_of_maps_to (s:=D) (t:=univ) (g:=c) (fun _ _ => mem_univ _) f

theorem killed_form (π : Equiv.Perm α) (q y : V → ℝ) (u : α → ℝ)
    (hu : u = extend c D y) :
    u ⬝ᵥ (killed c D π q *ᵥ u) = ∑ i, (u i ^2 - u i * (q (c i) * u (π i))) := by
  have hx (i) (hi : i ∉ D) : u i = 0 := by rw [hu,extend,ite_eq_right hi]
  unfold dotProduct
  rw [← sum_subset (subset_univ D) (by intro i _ hi;rw [hx i hi,zero_mul]),
    ← sum_subset (subset_univ D) (by intro i _ hi;rw [hx i hi];ring),← pool_sum c,← pool_sum c]
  apply sum_congr rfl
  intro v _
  have he (i) (hi : i ∈ pool c D v) :
      u i * (killed c D π q *ᵥ u) i =
        y v ^ 2 + y v * q v * (averageRow c D π v ⬝ᵥ u) := by
    obtain ⟨hi,hc⟩ := (in_pool c D).mp hi
    have h1 : eye i ⬝ᵥ u = u i := congrFun (one_mulVec u) i
    have h2 : u i = y v := by rw [hu,extend,ite_eq_left hi,hc]
    rw [mulVec,killed,pick_apply,ite_eq_left hi,Pi.add_apply,add_dotProduct,
      smul_dotProduct,smul_eq_mul,h1,h2,hc]
    ring
  have hf (i) (hi : i ∈ pool c D v) :
      u i ^ 2 - u i * (q (c i) * u (π i)) = y v ^ 2 + y v * q v * (-u (π i)) := by
    obtain ⟨hi,hc⟩ := (in_pool c D).mp hi
    have h2 : u i = y v := by rw [hu,extend,ite_eq_left hi,hc]
    rw [h2,hc]; ring
  rw [sum_congr rfl he,sum_congr rfl hf,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const (b:=averageRow c D π v ⬝ᵥ u),nsmul_eq_mul,row_total]

theorem lower_energy (π : Equiv.Perm α) {q : V → ℝ} (hq : ∀ v, q v ∈ Set.Icc (0:ℝ) 1)
    {u : α → ℝ} {y : V → ℝ} (hu : u = extend c D y) :
    energy π u ≤ 4 * (u ⬝ᵥ (killed c D π q *ᵥ u)) := by
  apply (sum_le_sum (s:=univ) (fun i _ => edge_bound (u i) (u (π i)) (hq (c i)))).trans
  rw [killed_form c D π q y u hu,← mul_sum,sum_sub_distrib,sum_add_distrib,
    Equiv.sum_comp π (fun i => u i ^ 2),sum_sub_distrib]
  simp only [mul_assoc,← mul_sum]
  linarith

end Dilute.Route
