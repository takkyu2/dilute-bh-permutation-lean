module

public import Gas.WingRead

/-!
# The occupation envelope integrated against the contact clock
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

theorem spread_average {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2*z.h^2) (c y : z.Point) :
    (∑ x, spread z.h c x * walk z.L t y x) ≤ spread z.h c y * walkCost := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (z.tilt_start ht hu y) (spread_pos _ _ _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm, mul_comm (spread _ _ x)]
  apply mul_le_mul_of_nonneg_left _ (walk_nonneg ht _ _)
  rw [spread,spread,← Real.exp_add,Real.exp_le_exp]
  have hh := z.a.hp
  field_simp
  linarith only [sep_triangle c y x,sep_nn y x]

theorem read_factor {t u : ℝ} (c : z.Point) (f : z.Point → ℝ) :
    feeMass z.h c (walk z.L t * diagonal f * walk z.L u) =
    ∑ p, (∑ x, spread z.h c x * walk z.L t p x) *
      (∑ y, spread z.h c y * walk z.L u p y) * f p := by
  unfold feeMass
  have he (x y) : (walk z.L t * diagonal f * walk z.L u) x y =
      ∑ p, walk z.L t x p * f p * walk z.L u p y := by
    rw [Matrix.mul_apply];simp only [mul_diagonal]
  simp only [he,mul_sum]
  conv_rhs => simp only [sum_mul,mul_sum]
  rw [sum_comm]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _ => by rw [walk_symm t x p];ring

def areaFactor := walkCost^2*30000*12^3

theorem area_pos : 0 < areaFactor := by have := walkCost_pos;unfold areaFactor;positivity

theorem localTime_nn (c : z.Point) (w : z.Path) : 0 ≤ z.localTime c w :=
  sum_nonneg fun _ _ => mul_nonneg (z.tax_nn _) (halo_pos _ _ _).le

namespace Fine
variable {z : Trial D} (a : z.Fine)
include a

theorem both_times (i : z.Tick) : z.before i ∈ Set.Icc 0 (2*z.h^2) ∧
    z.after i ∈ Set.Icc 0 (2*z.h^2) := by
  have hx := z.delay_nn i
  have ht := a.duration i
  have hh := z.a.span_cap
  simp only [before,after,Set.mem_Icc]
  split <;> constructor <;> constructor <;> linarith

theorem fee_occupancy (c : z.Point) (i : z.Tick) :
    z.freeCost c (fun w => halo (3*z.h) c (z.reading i w)) ≤ areaFactor * z.h^3 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := a.both_times i
  rw [freeCost,feeMean_apply,a.single_read,z.read_factor]
  have hh := z.a.hp
  calc
    _ ≤ ∑ p, walkCost^2 * halo (12*z.h) c p := by
      apply sum_le_sum
      intro p _
      have h := mul_le_mul (z.spread_average h1 h2 c p) (z.spread_average h3 h4 c p)
        (sum_nonneg fun _ _ => mul_nonneg (spread_pos _ _ _).le (walk_nonneg h3 _ _))
        (mul_nonneg (spread_pos _ _ _).le walkCost_pos.le)
      apply (mul_le_mul_of_nonneg_right h (halo_pos _ _ _).le).trans_eq
      rw [← sq,mul_pow,mul_comm (spread _ _ _ ^ 2),mul_assoc]
      congr 1
      rw [spread,halo,halo,sq,← Real.exp_add,← Real.exp_add]
      congr 1;ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (halo_sum
        (show 1 ≤ 12*z.h by linarith only [z.a.big,z.a.h1]) c) (sq_nonneg _)).trans_eq
        (by unfold areaFactor;ring)

theorem fee_time (c : z.Point) :
    z.freeCost c (z.localTime c) ≤ (10*D*areaFactor) * z.h^3 := by
  rw [show z.localTime c = fun w => ∑ i, z.tax i * halo (3*z.h) c (z.reading i w) from rfl,
    Stat.sum_apply _ _ (fun i w => z.tax i * halo (3*z.h) c (z.reading i w))]
  simp only [Stat.scale]
  apply (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (a.fee_occupancy c i) (z.tax_nn i)).trans
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right a.tax_sum (mul_nonneg area_pos.le
    (pow_nonneg z.a.hp.le _))).trans_eq (by ring)

theorem localTime_le (c : z.Point) (w : z.Path) : z.localTime c w ≤ 10*D :=
  (sum_le_sum (s:=univ) fun i _ => mul_le_of_le_one_right (z.tax_nn i)
    (halo_le (mul_nonneg (by norm_num) z.a.hp.le) c (z.reading i w))).trans a.tax_sum

end Fine

theorem time_bound (hd : 0 < D) :
    ∃ K > (0:ℝ), Typical (D:=D) (fun z w => ∀ c,
      (∑ j, z.localTime c (w j)) ≤ K*z.loadB) := by
  have := area_pos
  obtain ⟨K,hK,r,hr,he⟩ := bounded_test (D:=D) hd
    (show 0 < 10*D by positivity) (show 0 < 10*D*areaFactor by positivity)
  refine ⟨K,hK,Typical.allSites hr ?_⟩
  filter_upwards [he,fine_mesh D] with z hz hf c
  exact hz c (z.localTime c) (z.localTime_nn c) (hf.localTime_le c) (hf.fee_time c)

end Trial

end Dilute
