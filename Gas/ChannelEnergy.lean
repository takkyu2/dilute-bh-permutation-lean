module

public import Gas.Channels

/-!
# Two-layer energy comparison with only one directed family of bundles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {n : ℕ} {π : Equiv.Perm α} {K : Finset α} {i j : α} {m d r : ℝ}

namespace Grid
variable (G : Grid α V n)

def aVal (f : V → ℝ) (x : Site n) := if G.A x = G.A 0 then 0 else f (G.A x)
def bVal (f : V → ℝ) (x : Site n) := f (G.B x)

def surviving (K : Finset α) (f : V → ℝ) := extend G.c (G.rest \ K) f

variable {G}

omit [Fintype V] in
theorem read_link {x y : Site n} (hk : Closed π K) (f : V → ℝ) (hi : i ∈ G.bundle π x y \ K) :
    G.surviving K f i = G.aVal f x ∧ G.surviving K f (π i) = G.bVal f y := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨ha,hb⟩ := G.in_bundle.mp hi
  simp [surviving,extend,mem_sdiff,G.in_rest,ha,hb,hk i,hn,G.sep,aVal,bVal]

theorem Supply.cross (h : G.Supply π m d) (hk : Closed π K) (hs : K ⊆ G.rest)
    (hr : 0 ≤ r) (hf : Safe G.c G.active r K) (f : V → ℝ)
    (R : Site n → Site n) (hl : ∀ x, link x (R x)) :
    (m-r) * (∑ x, (G.aVal f x - G.bVal f (R x))^2) ≤ energy π (G.surviving K f) := by
  let t (i) := (G.surviving K f i - G.surviving K f (π i))^2
  have ht (i) : 0 ≤ t i := sq_nonneg _
  have hv (x) : m-r ≤ ((G.bundle π x (R x) \ K).card:ℝ) :=
    sub_le_iff_le_add.mpr ((h.lower x _ (hl x)).trans (G.retain hs hr hf _ _ _))
  rw [mul_sum]
  apply le_trans (b:=∑ x, ∑ i ∈ pool G.c univ (G.A x), t i)
  · apply sum_le_sum
    intro x _
    apply (mul_le_mul_of_nonneg_right (hv x) (sq_nonneg _)).trans
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ G.bundle π x (R x) \ K, t i)
    · exact le_of_eq (sum_congr rfl fun i hi => by
        obtain ⟨h1,h2⟩ := read_link hk f hi
        rw [← h1,← h2])
    exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
      (in_pool _ _).mpr ⟨mem_univ _,(G.in_bundle.mp (mem_sdiff.mp hi).1).1⟩) (fun i _ _ => ht i)
  rw [← sum_image (f:=fun v => ∑ i ∈ pool G.c univ v, t i) G.ai.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
    sum_nonneg fun i _ => ht i)).trans_eq (pool_sum G.c _ t)

theorem Supply.axis (h : G.Supply π m d) (hk : Closed π K) (hs : K ⊆ G.rest)
    (hr : 0 ≤ r) (hm : r < m) (hf : Safe G.c G.active r K) (f : V → ℝ) (a : Axis) :
    (m-r) * (∑ x, (G.aVal f (x + step n a) - G.aVal f x)^2) ≤
      4 * energy π (G.surviving K f) := by
  have h1 := h.cross hk hs hr hf f id (fun _ => Or.inl rfl)
  have h2 := h.cross hk hs hr hf f (fun x => x + step n a) (fun _ => Or.inr ⟨a,rfl⟩)
  let q (x) := (G.aVal f x - G.bVal f x)^2
  have he : (∑ x, q (x + step n a)) = ∑ x, q x := Equiv.sum_comp (Equiv.addRight _) _
  have hi (x : Site n) : (G.aVal f (x + step n a) - G.aVal f x)^2 ≤
      2*q (x + step n a) + 2*(G.aVal f x - G.bVal f (x + step n a))^2 := by
    unfold q
    linarith only [sq_nonneg (G.aVal f (x + step n a)+G.aVal f x-2*G.bVal f (x + step n a))]
  have hh := sum_le_sum (s:=univ) fun x _ => hi x
  rw [sum_add_distrib,← mul_sum,← mul_sum,he] at hh
  apply (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm.le)).trans
  change (m-r) * (∑ x, q x) ≤ _ at h1
  linarith only [h1,h2]

end Grid

end Dilute.Route
