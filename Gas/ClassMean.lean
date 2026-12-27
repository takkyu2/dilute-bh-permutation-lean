module

public import Gas.Weights

/-!
# Exact class averages and total variation of central laws
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {p q : Perm N → ℝ} {M : Shape}

def E (N : ℕ) (f : Shape → ℝ) := ∑ M ∈ classes N, weight M * f M

theorem profile_sum_eq (N : ℕ) (f : Shape → ℝ) :
    ∑ π : Perm N, f (profile π) = order N * E N f := by
  rw [← sum_fiberwise_of_maps_to (g := @profile N) (t := classes N)
    (fun π _ => profile_mem π),E,mul_sum]
  refine sum_congr rfl fun M hM => ?_
  refine (sum_congr rfl (g := fun _ => f M) (fun π hπ =>
    congrArg f (mem_filter.mp hπ).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,profile_card hM,mul_assoc]

theorem E_const (N : ℕ) (c : ℝ) : E N (fun _ => c) = c := by
  apply mul_left_cancel₀ (order_pos N).ne'
  rw [← profile_sum_eq,sum_const,card_univ,nsmul_eq_mul];rfl

theorem weight_sum (N : ℕ) : ∑ M ∈ classes N, weight M = 1 := by simpa [E] using E_const N 1

theorem E_mono {f g : Shape → ℝ} (h : ∀ M ∈ classes N, f M ≤ g M) :
    E N f ≤ E N g :=
  sum_le_sum fun M hM => mul_le_mul_of_nonneg_left (h M hM) (weight_nn _)

theorem E_congr {f g : Shape → ℝ} (h : ∀ M ∈ classes N, f M = g M) :
    E N f = E N g := sum_congr rfl fun M hM => congrArg _ (h M hM)

theorem E_add (N : ℕ) (f g : Shape → ℝ) :
    E N (fun M => f M + g M) = E N f + E N g := by simp only [E,mul_add,sum_add_distrib]

theorem E_sub (N : ℕ) (f g : Shape → ℝ) :
    E N (fun M => f M - g M) = E N f - E N g := by simp only [E,mul_sub,sum_sub_distrib]

theorem E_sum {ι : Type} (N : ℕ) (I : Finset ι) (f : ι → Shape → ℝ) :
    E N (fun M => ∑ i ∈ I, f i M) = ∑ i ∈ I, E N (f i) := by
  simp only [E,mul_sum];exact sum_comm

theorem E_scale (N : ℕ) (r : ℝ) (f : Shape → ℝ) :
    E N (fun M => r * f M) = r * E N f := by
  unfold E;rw [mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_abs (N : ℕ) (f : Shape → ℝ) : |E N f| ≤ E N (fun M => |f M|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun _ _ => by rw [abs_mul,abs_of_nonneg (weight_nn _)]

def density (p : Perm N → ℝ) (M : Shape) :=
  if h : M ∈ classes N then order N * p (representative h).choose else 0

theorem density_nn (h : ∀ π, 0 ≤ p π) (M : Shape) : 0 ≤ density p M := by
  unfold density;split
  · exact mul_nonneg (order_pos _).le (h _)
  exact le_rfl

theorem Central.evaluate (hp : Central p) (π : Perm N) :
    density p (profile π) = order N * p π := by
  rw [density,dite_eq_left (profile_mem π),hp (profile_conj.mpr (representative (profile_mem π)).choose_spec)]

theorem Central.total (hp : Central p) : E N (density p) = ∑ π, p π := by
  apply mul_left_cancel₀ (order_pos N).ne'
  rw [← profile_sum_eq];simp only [hp.evaluate,mul_sum]

theorem Central.expectation (hp : Central p) (f : Shape → ℝ) :
    E N (fun M => density p M * f M) = ∑ π, p π * f (profile π) := by
  apply mul_left_cancel₀ (order_pos N).ne'
  rw [← profile_sum_eq];simp only [hp.evaluate,mul_sum,mul_assoc]

theorem Central.distance (hp : Central p) (hq : Central q) :
    E N (fun M => |density p M - density q M|) = 2 * tv p q := by
  apply mul_left_cancel₀ (order_pos N).ne'
  rw [← profile_sum_eq,tv,mul_div_cancel₀ _ two_ne_zero]
  simp only [hp.evaluate,hq.evaluate,← mul_sub,abs_mul,abs_of_pos (order_pos N),← mul_sum]

end Dilute
