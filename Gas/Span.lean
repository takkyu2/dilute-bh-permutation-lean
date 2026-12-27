module

public import Gas.Diffusion
public import Gas.Clock

/-!
# A mesh spanning two short diffusion windows
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D g t : ℝ} {n : ℕ}

def bridgeFactor (D : ℝ) := (6*D)^3 / heatFloor D

theorem bridgeFactor_pos (hd : 0 < D) : 0 < bridgeFactor D :=
  div_pos (by positivity) (heatFloor_pos D)

theorem span_eventual (hd : 4096 ≤ D) (hl : 2*D^4 ≤ side L) :
    ∀ᶠ n in atTop, Span L n (clock (window L D) n) D := by
  have hw := window_pos L (by linarith : 0 < D)
  filter_upwards [eventually_gt_atTop 0, (clock_lim (window L D)).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/16 by norm_num))] with n hn he
  exact ⟨hd,hl,div_pos hw (Nat.cast_pos.mpr hn),he.le,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'⟩

namespace Span
variable (a : Span L n t D) (hg : 0 ≤ g)

include a in
theorem d1 : 1 ≤ D := by linarith [a.big]

include a in
theorem dp : 0 < D := zero_lt_one.trans_le a.d1

include a in
theorem l16 : 16 ≤ side L :=
  le_trans (by norm_num : (16:ℝ) ≤ 2*4096^4) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) a.big 4) zero_le_two).trans a.large)

include a in
theorem short : n*t ≤ side L^2/2 := by
  have hp := a.dp
  rw [a.width,window]
  exact div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith [a.d1])

include a in
theorem green_bound (x y : Site L) : green n t x y ≤ 1 := by
  have h (p : Site L) : symbol n t (eig p) * wave p (x-y) ≤
      (if p = 0 then side L ^ 2/2 else 0) + (eig p)⁻¹ + t := by
    apply (mul_le_of_le_one_right (sym_pos n a.pos.le _) (le_trans (le_abs_self _)
      (wave_abs p (x-y)))).trans
    by_cases hp : p = 0
    · subst p;rw [eig_zero,sym_zero,ite_eq_left rfl, _root_.inv_zero,add_zero]
      exact a.short.trans (le_add_of_nonneg_right a.pos.le)
    rw [ite_eq_right hp,zero_add]
    exact sym_le _ a.pos.le (eig_pos hp)
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [green_fourier,mul_one]
  apply (sum_le_sum (s := univ) fun p _ => h p).trans
  rw [sum_add_distrib,sum_add_distrib,zero_in_sum,sum_const,card_univ,nsmul_eq_mul]
  change _ + volume L * t ≤ _
  have hh : side L^2 * 16 ≤ volume L := by
    rw [vol,pow_succ]
    exact mul_le_mul_of_nonneg_left a.l16 (sq_nonneg _)
  linarith only [hh,inv_sum L,mul_le_mul_of_nonneg_left a.fine (volume_pos L).le,volume_pos L]

theorem one :
    (two L hg a.pos.le n).single (fun _ => 1) = walk L (n*t+n*t) := by
  rw [two,Segment.link_single_free,slice_single,← walk_add]

theorem bounds (x y : Site L) :
    heatFloor D/volume L ≤ (two L hg a.pos.le n).single (fun _ => 1) x y ∧
    (two L hg a.pos.le n).single (fun _ => 1) x y ≤ (6*D)^3/volume L := by
  have ht : window L D ≤ n*t+n*t := by
    rw [← a.width]; exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) a.pos.le)
  rw [a.one]
  exact ⟨heat_floor a.big a.large ht (by linarith [a.short]) x y,heat_ceiling a.d1 ht x y⟩

theorem bridge : Bridge (two L hg a.pos.le n) where
  pos x y := (div_pos (heatFloor_pos D) (volume_pos L)).trans_le (a.bounds hg x y).1

include a in
theorem ratio (x y z : Site L) {s : ℝ} (hs : window L D ≤ s) :
    walk L s x z ≤ bridgeFactor D * walk L (n*t+n*t) x y := by
  have hl := heat_floor a.big a.large (show window L D ≤ n*t+n*t by
    rw [← a.width];exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) a.pos.le))
    (by linarith [a.short]) x y
  refine (heat_ceiling a.d1 hs x z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (bridgeFactor_pos a.dp).le)
  have := heatFloor_pos D
  have := volume_pos L
  unfold bridgeFactor
  exact le_of_eq (by field_simp)

end Span

end Dilute
