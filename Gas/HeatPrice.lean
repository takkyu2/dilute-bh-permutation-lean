module

public import Gas.HeatLaplacian

/-!
# Exchange into a single heat packet and the mean density it probes
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β M R t d : ℝ} {w : Landscape L} {p : Landscape L}

def localMean (N : ℕ) (g β : ℝ) (w p : Landscape L) :=
  ∑ x, p x * occupationMean N g β w x

theorem trace_walk_nn (ht : 0 ≤ t) (L : ℕ) : 0 ≤ (walk L t).trace :=
  sum_nonneg fun _ _ => walk_nonneg ht _ _

theorem packet_pop (N : ℕ) (g β : ℝ) (w : Landscape L) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : blockSum (packet p) (oneBody N g β w) ≤ localMean N g β w p := by
  have he := sum_nonneg (s:=univ) fun x _ => mul_nonneg (hp x)
    (sum_nonneg (s:=univ) fun y _ => mul_nonneg (hp y) (spread_pos N g β w x y))
  simp only [spread,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (p _) 2,← mul_sum,← sum_mul,hs,one_mul] at he
  rw [packet_value,localMean]
  linarith only [he]

theorem packet_pair (N : ℕ) (g : ℝ) (hb : 0 ≤ β) (w : Landscape L) (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, p x ≤ M) :
    ∑ x, packet p x x * localPair N g β w (walk L t) x ≤
      M * (N+1:ℕ) * localMean (N+1) g β w p := by
  rw [localMean,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [packet,Matrix.of_apply]
  apply (mul_le_mul_of_nonneg_left (localPair_walk N g β w ht x) (mul_nonneg (hp x) (hp x))).trans
  rw [show M * ((N+1:ℕ):ℝ) * (p x * occupationMean (N+1) g β w x) =
      M*p x*(((N+1:ℕ):ℝ)*occupationMean (N+1) g β w x) by ring]
  have hh := occupationMean_pos (N+1) g hb w x
  have hx := hp x
  have hm := hx.trans (hu x)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hu x) hx)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hh) (by positivity) (by positivity)

theorem walk_pair (N : ℕ) (g : ℝ) (hb : 0 ≤ β) (w : Landscape L) (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {q : ℝ} (hu : ∀ x : Site L, walk L t x x ≤ q) :
    ∑ x, walk L t x x * localPair N g β w (packet p) x ≤
      q * (N+1:ℕ) * localMean (N+1) g β w p := by
  have he (x : Site L) : walk L t x x = walk L t 0 0 := by
    simpa using walk_shift t 0 0 x
  simp_rw [he]
  rw [← mul_sum,localPair_sum,← mul_assoc]
  have hh := walk_nonneg ht (0:Site L) 0
  exact mul_le_mul (mul_le_mul (hu 0) (Nat.cast_le.mpr (Nat.le_succ _))
    (Nat.cast_nonneg _) (hh.trans (hu _))) (packet_pop _ _ _ _ hp hs)
    (packet_nonneg _ _ hb _ _ hp) (mul_nonneg (hh.trans (hu _)) (Nat.cast_nonneg _))

theorem heat_rate {b : Landscape L} (N : ℕ) (hg : 0 ≤ g) (hb : 0 ≤ β) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ x y, oneBody (N+1) g β w x y ≤ b x)
    (ht : 0 < t) (c : Site L) :
    -(3*(∑ x, walk L t c x * b x)/t) ≤ blockSum (packet (walk L t c)) (bodyRate N g β w) := by
  have hh (x) : -(3*b x/t) ≤ ∑ y, walk L t c y * bodyRate N g β w x y :=
    (heat_lap_lower ht (oneBody_nonneg (N+1) g hb w x) (hm x) c).trans
      (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (rate_one N hg hb w hw x y)
        (walk_nonneg ht.le _ _))
  have he := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hh x) (walk_nonneg ht.le c x)
  rw [packet_value]
  refine le_trans ?_ he
  simp only [mul_neg,← mul_div_assoc,mul_left_comm (walk L t c _) 3,← mul_sum, sum_neg_distrib,← sum_div]
  exact le_rfl

theorem heat_field (hw : ∀ x, w x ≤ d) (hd : 0 ≤ d) (hR : 0 < R)
    (hl : R ≤ side L) (c : Site L) :
    blockSum (packet (walk L (R^2) c)) (fun x y => oneSite w x y) ≤
      (3/R^2+d)*(5/R^3) := by
  have hh := heat_peak L hR hl le_rfl c
  have ht := sq_pos_of_pos hR
  have he : weightSize (walk L (R^2) c) ≤ 5/R^3 := by
    apply le_trans (sum_le_sum (s:=univ) fun y _ =>
      show walk L (R^2) c y ^ 2 ≤ 5/R^3 * walk L (R^2) c y by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hh y) (walk_nonneg ht.le _ _))
    rw [← mul_sum,walk_row,mul_one]
  apply (packet_field w _ hw).trans
  have hk : walk L (R^2) c ⬝ᵥ lap L *ᵥ walk L (R^2) c ≤ 3*(5/R^3)/R^2 :=
    heat_lap_upper ht (walk_nonneg ht.le c) hh c
  exact (add_le_add hk (mul_le_mul_of_nonneg_left he hd)).trans_eq (by ring)

end Dilute
