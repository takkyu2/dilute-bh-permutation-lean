module

public import Gas.Peak
public import Gas.ChannelBound

/-!
# A bound on the largest class of marked slots
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {n : ℕ} {π : Equiv.Perm α} {K : Finset α} {i j : α} {m d r : ℝ}

variable {G : Grid α V n} {w : Equiv.Perm α → ℝ} {C t : ℝ}

structure Budget (n : ℕ) (m d r C t : ℝ) : Prop where
  rc : 1 ≤ r
  small : r < m
  res : 0 ≤ C
  comparison : 98*d ≤ (m-r)*C
  tail : 2 * volume n * Real.exp (-(exponent C*r)) * d ≤ r
  tp : 0 < t
  variance : d*(1+4*r) ≤ t^2

namespace Grid

theorem local_peak (a : Symmetry G.c G.rest w) (hn : ∀ π, 0 ≤ w π)
    (hp : ∀ π, w π ≠ 0 → G.Supply π m d) (hd : ∀ v ∈ G.active, G.size v ≤ d)
    (b : Budget n m d r C t) (v : V) (hv : v ∈ G.active) :
    ∑ π, w π * peak (dest π G.rest) (pool G.c G.rest v) ≤ (∑ π, w π) * t := by
  let I := pool G.c G.rest v
  let W := ∑ π, w π
  let k := (I.card:ℝ)
  have hW : 0 ≤ W := sum_nonneg fun _ _ => hn _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hk' : k ≤ d :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))).trans (hd v hv)
  have hr := zero_le_one.trans b.rc
  have h1 := a.local_loss hn b.res hr (fun π hπ =>
    (hp π hπ).prepared hr b.small b.res b.comparison) hv
  have h2 : (G.active.card:ℝ) * Real.exp (-(exponent C*r)) * k ≤ r :=
    (mul_le_mul (mul_le_mul_of_nonneg_right G.active_card (Real.exp_pos _).le) hk' hk
      (mul_nonneg (mul_nonneg zero_le_two (volume_pos _).le) (Real.exp_pos _).le)).trans b.tail
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hW)
  have hpairs : (∑ π, w π * pairs (dest π G.rest) I) ≤ W*t^2 := by
    apply (a.pairs_bound hn v).trans
    change ∑ π, w π * (k+2*k*((pool G.c (missed π G.rest) v).card:ℝ)) ≤ _
    simp only [mul_add,sum_add_distrib,mul_left_comm (w _) (2*k),← mul_sum,← sum_mul]
    have hv' := (mul_le_mul_of_nonneg_right hk' (show 0 ≤ 1+4*r by positivity)).trans b.variance
    change W*k + _ ≤ _
    unfold W at *
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hk),
      mul_le_mul_of_nonneg_left hv' hW]
  have he := sum_le_sum (s:=univ) fun π _ =>
    mul_le_mul_of_nonneg_left (peak_pairs (dest π G.rest) I b.tp) (hn π)
  simp only [mul_left_comm (w _) (2*t),← mul_sum,mul_add,sum_add_distrib,← sum_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by have := b.tp;positivity)
  unfold W I at *
  linarith only [he,hpairs]

def marked (G : Grid α V n) := univ.filter fun i => ∃ y, G.c i = G.B y

omit [Fintype V] [DecidableEq α] in
theorem marked_sum (G : Grid α V n) (f : α → ℝ) :
    ∑ x, ∑ i ∈ pool G.c G.rest (G.B x), f i = ∑ i ∈ G.marked, f i := by
  rw [← sum_fiberwise_of_maps_to (g:=G.c) (t:=univ.image G.B) (by
    intro i hi
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨x,mem_univ _,hx.symm⟩),sum_image G.bi.injOn]
  apply sum_congr rfl
  intro x _
  congr 1
  ext i
  simp only [in_pool,mem_filter,marked,in_rest,mem_univ,true_and]
  refine ⟨fun h => ⟨⟨_,h.2⟩,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  rw [h.2];exact G.sep _ _

theorem peak_bound (a : Symmetry G.c G.rest w) (hn : ∀ π, 0 ≤ w π)
    (hp : ∀ π, w π ≠ 0 → G.Supply π m d) (hd : ∀ v ∈ G.active, G.size v ≤ d)
    (b : Budget n m d r C t) :
    ∑ π, w π * peak (dest π G.rest) G.marked ≤ (∑ π, w π) * (volume n*t) := by
  have he (π : Equiv.Perm α) : peak (dest π G.rest) G.marked ≤
      ∑ x, peak (dest π G.rest) (pool G.c G.rest (G.B x)) := by
    apply peak_le
    intro z
    rw [count,← G.marked_sum]
    exact sum_le_sum fun x _ => to_peak _ _ _
  apply (sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (he π) (hn _)).trans
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s:=univ) fun x _ => local_peak a hn hp hd b _ (G.B_active x)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,volume,mul_left_comm])

end Grid

end Dilute.Route
