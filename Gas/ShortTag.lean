module

public import Gas.SizeBias

/-!
# The length of the cycle containing a specified name
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {p b : Perm N → ℝ} {A δ : ℝ} {j : ℕ}

theorem len_conj (π σ : Perm N) (x : Fin N) : len (σ * π * σ⁻¹) (σ x) = len π x := by
  have he : orbit (σ * π * σ⁻¹) (σ x) = (orbit π x).image σ := by
    ext y
    obtain ⟨z,rfl⟩ := σ.surjective y
    simp [Equiv.Perm.sameCycle_conj,
      σ.injective.eq_iff]
  rw [len,he,card_image_of_injective _ σ.injective];rfl

theorem Central.len_sum (hp : Central p) (x y : Fin N) (f : ℕ → ℝ) :
    ∑ π, p π * f (len π y) = ∑ π, p π * f (len π x) := by
  let σ := Equiv.swap x y
  have hh : y = σ x := (Equiv.swap_apply_left _ _).symm
  rw [hh]
  symm
  apply Fintype.sum_equiv (MulAut.conj σ).toEquiv
  intro π
  change _ = p (σ * π * σ⁻¹) * f (len (σ * π * σ⁻¹) (σ x))
  rw [len_conj,hp (isConj_iff.mpr ⟨σ,rfl⟩ : IsConj π (σ * π * σ⁻¹))]

theorem Central.marked (hp : Central p) (x : Fin N) (j : ℕ) :
    N * (∑ π, p π * indicator j (len π x)) =
      E N (fun M => Dilute.marked j M * density p M) := by
  have he (π : Perm N) : Dilute.marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  simp_rw [mul_comm (Dilute.marked j _) (density p _)]
  rw [hp.expectation]
  simp only [he,mul_sum]
  rw [sum_comm]
  simp_rw [hp.len_sum x _ (indicator j)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

def smallAt (k : ℕ) (x : Fin N) (π : Perm N) : ℝ := if len π x ≤ k then 1 else 0

theorem smallAt_nn (k : ℕ) (x : Fin N) (π : Perm N) : 0 ≤ smallAt k x π := by
  unfold smallAt;split <;> norm_num

theorem Regular.smallAt_le (h : Regular p b A δ) (hp : ∑ π, p π = 1)
    (x : Fin N) (hk : k+k ≤ N) :
    (∑ π, p π * smallAt k x π) ≤ k * (2*A+N*δ) / N := by
  have hn : 0 < N := Fin.pos x
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm _ (N:ℝ)]
  have he (π : Perm N) : smallAt k x π = ∑ j ∈ Icc 1 k, indicator j (len π x) := by
    simp [smallAt,indicator,show 1 ≤ len π x from len_pos π x]
  simp only [he,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2*A+N*δ) fun j hj => ?_).trans_eq ?_
  · obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    rw [← mul_sum,h.central.marked]
    exact (h.smooth hp).marked_small h1 (by omega)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

end Dilute
