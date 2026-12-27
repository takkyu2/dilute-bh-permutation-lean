module

public import Gas.HeatPrice

/-!
# Finite lower test for the particle content of a specified region
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β M R t d q E U A : ℝ} {w : Landscape L}

theorem localMean_nn (N : ℕ) (g : ℝ) (hb : 0 ≤ β) (w p : Landscape L) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ localMean N g β w p :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (occupationMean_pos _ _ hb _ _)

theorem heat_demand {b : Landscape L} (hg : 0 ≤ g) (hb : 0 < β) (hm : 0 ≤ M) (hd : 0 ≤ d)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x ≤ d)
    (hM : ∀ x y, oneBody (N+1) g β w x y ≤ b x)
    (ht : 0 < t) (hq : ∀ x : Site L, walk L t x x ≤ q)
    (hU : (walk L t).trace ≤ U) (he : 0 ≤ E)
    (hE : blockSum (walk L t) (fun x y => oneSite w x y) ≤ E)
    (ha : 0 ≤ A) (hA : A ≤ blockSum (walk L t) (bodyRate N g β w))
    (hr : 1 ≤ R) (hl : R ≤ side L) (c : Site L)
    (hB : (∑ x, walk L (R^2) c x * b x) ≤ M) :
    let z := localMean (N+1) g β w (walk L (R^2) c)
    1/(10000*R^3)*A ≤
      (3/R^2+d)*(5/R^3)*(N+1:ℕ) + 2*g*(5/R^3 * (N+1:ℕ) * z) +
      (E*z + 2*g*(q * (N+1:ℕ) * z) + U*(3*M/R^2)) := by
  intro z
  have hp : 0 < R := by linarith
  let p := walk L (R^2) c
  have hn : ∀ x, 0 ≤ p x := walk_nonneg (sq_nonneg _) c
  have hh : ∑ x, p x = 1 := walk_row _ _
  have hx := smooth_exchange N hg hb w p hn ht.le
  rw [mixing_eq,mixing_eq,packet_trace] at hx
  have hp' := heat_peak L hp hl le_rfl c
  have hk := mul_le_mul (heat_field hu hd hp hl c) (block_ceiling (N+1) g β w ht.le)
    (show 0 ≤ blockSum (walk L t) (oneBody (N+1) g β w) from sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (walk_nonneg ht.le i j) (oneBody_nonneg _ _ hb.le _ _ _))
    (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (packet_pair N g hb.le w ht.le hn hp')
    (by positivity : 0 ≤ 2*g)
  have h2 := mul_le_mul hE (packet_pop (N+1) g β w hn hh) (packet_nonneg _ _ hb.le _ _ hn) he
  have h3 := mul_le_mul_of_nonneg_left (walk_pair N g hb.le w ht.le hn hh hq)
    (by positivity : 0 ≤ 2*g)
  have h4 := mul_le_mul_of_nonneg_left (heat_rate N hg hb.le hw hM (sq_pos_of_pos hp) c)
    (trace_walk_nn ht.le L)
  have hh' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg R)) (trace_walk_nn ht.le L)
  have h5 := mul_le_mul (heat_square hr (sq_nonneg R) le_rfl c) hA ha
    (show 0 ≤ weightSize p from sum_nonneg fun _ _ => sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ 3*M/R^2)
  unfold z p at *
  linarith only [hx,h1,h2,h3,h4,h5,h6,hk,hh']

end Dilute
