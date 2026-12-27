module

public import Gas.ChannelEnergy

/-!
# Uniform resistance after deleting any small balanced family of slots
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {n : ℕ} {π : Equiv.Perm α} {K : Finset α} {i j : α} {m d r : ℝ}

namespace Grid
variable {G : Grid α V n}

theorem Supply.a_estimate (h : G.Supply π m d) (hk : Closed π K) (hs : K ⊆ G.rest)
    (hr : 0 ≤ r) (hm : r < m) (hf : Safe G.c G.active r K) (f : V → ℝ) (x : Site n) :
    (m-r) * (G.aVal f x)^2 ≤ 48 * energy π (G.surviving K f) := by
  have he := sum_le_sum (s:=univ) fun a _ => h.axis hk hs hr hm hf f a
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  simp only [Axis,Fintype.card_fin,Nat.cast_ofNat] at he
  have hh := resistance3 (G.aVal f) x 0
  rw [show G.aVal f 0 = 0 by simp [aVal],sub_zero] at hh
  apply (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm.le)).trans
  linarith only [he]

theorem Supply.b_estimate (h : G.Supply π m d) (hk : Closed π K) (hs : K ⊆ G.rest)
    (hr : 0 ≤ r) (hm : r < m) (hf : Safe G.c G.active r K) (f : V → ℝ) (x : Site n) :
    (m-r) * (G.bVal f x)^2 ≤ 98 * energy π (G.surviving K f) := by
  have h1 := h.cross hk hs hr hf f id (fun _ => Or.inl rfl)
  have ht : (m-r) * (G.aVal f x-G.bVal f x)^2 ≤ energy π (G.surviving K f) :=
    (mul_le_mul_of_nonneg_left
      (single_le_sum (f:=fun z => (G.aVal f z-G.bVal f z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ x)) (sub_nonneg.mpr hm.le)).trans h1
  linarith only [ht,h.a_estimate hk hs hr hm hf f x,
    mul_nonneg (sub_nonneg.mpr hm.le) (sq_nonneg (2*G.aVal f x-G.bVal f x))]

theorem Supply.prepared (h : G.Supply π m d) (hr : 0 ≤ r) (hm : r < m)
    {C : ℝ} (_hc : 0 ≤ C) (hc' : 98*d ≤ (m-r)*C) :
    Prepared G.c G.rest G.active C r π := by
  intro K hs hk hf v hv
  refine ⟨h.remaining hm hf hv,fun f => ?_⟩
  have he : 0 ≤ energy π (G.surviving K f) := sum_nonneg fun _ _ => sq_nonneg _
  have hu : (m-r) * (f v)^2 ≤ 98 * energy π (G.surviving K f) := by
    rcases G.active_cases hv with ⟨x,rfl⟩|⟨x,rfl⟩
    · have hh := h.a_estimate hk hs hr hm hf f x
      rw [aVal,ite_eq_right (mem_erase.mp hv).1] at hh
      linarith only [hh,he]
    exact h.b_estimate hk hs hr hm hf f x
  have hd : ((pool G.c (G.rest \ K) v).card:ℝ) ≤ d :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))).trans (h.upper _ hv)
  have hd' := (Nat.cast_nonneg (α:=ℝ) _).trans hd
  apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  change _ ≤ (m-r) * (C * energy π (G.surviving K f))
  linarith only [mul_le_mul_of_nonneg_left hu hd',mul_le_mul_of_nonneg_right hc' he]

end Grid

end Dilute.Route
