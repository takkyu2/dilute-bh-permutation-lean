module

public import Gas.SampleTags

/-!
# From exchangeably sampled tags to any prescribed embedding
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {N k : ℕ} {e : Fin k ↪ Fin N} {π : Perm N}
variable {S : Finset (Fin N)} {w : Perm N → ℝ}

def aggregate (e : Fin k ↪ Fin N) (ρ : Perm k) (i j : Fin k) (π : Perm N) :=
  ∑ σ : Perm N, diff (moved e σ) ρ i j π

theorem transport (σ : Perm N) (e : Fin k ↪ Fin N) (π : Perm N) (ρ : Perm k) :
    Induces e π ρ → Induces (moved e σ) (σ*π*σ⁻¹) ρ := by
  intro h l
  obtain ⟨n,hn,he,ha⟩ := h l
  have hh (t : ℕ) : ((σ*π*σ⁻¹)^t) (moved e σ l) = σ ((π^t) (e l)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,ih]
      simp
  refine ⟨n,hn,by rw [hh,he,moved_apply],?_⟩
  rintro t ht hl ⟨v,hv⟩
  rw [hh,moved_apply] at hv
  exact ha t ht hl ⟨v,σ.injective hv⟩

theorem transport_iff (σ : Perm N) (e : Fin k ↪ Fin N) (π : Perm N) (ρ : Perm k) :
    Induces (moved e σ) (σ*π*σ⁻¹) ρ ↔ Induces e π ρ := by
  refine ⟨fun h => ?_, transport σ e π ρ⟩
  have he : moved (moved e σ) σ⁻¹ = e := Function.Embedding.ext fun _ => by simp
  have ht := transport σ⁻¹ _ _ _ h
  rw [he] at ht
  simpa [mul_assoc] using ht

theorem central_sum (h : Central w) (e : Fin k ↪ Fin N) (ρ : Perm k) (i j : Fin k) :
    ∑ π, w π * aggregate e ρ i j π = order N * ∑ π, w π * diff e ρ i j π := by
  have he (σ : Perm N) :
      ∑ π, w π * diff (moved e σ) ρ i j π = ∑ π, w π * diff e ρ i j π := by
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft σ |>.trans (Equiv.mulRight σ⁻¹)) _ _ fun π => ?_
    have hh : IsConj π (σ*π*σ⁻¹) := isConj_iff.mpr ⟨σ,rfl⟩
    simp only [Equiv.trans_apply,Equiv.coe_mulLeft,Equiv.coe_mulRight,diff,transport_iff,h hh]
  simp only [aggregate,mul_sum]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,order]
  rw [mul_sum]

theorem painted {n : ℕ} {p : Painting N n} (a : TwoSided p.T p.U p.x p.y w)
    (e : Fin k ↪ Fin N) (ρ : Perm k) (i j : Fin k) :
    (N:ℝ)*|∑ π, w π * aggregate e ρ i j π| ≤
      order N * price k * ∑ π, w π * (Top π p.outside + 1) := by
  simp only [aggregate,mul_sum]
  rw [sum_comm]
  have h1 := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun σ _ => Painting.tag_bias a (moved e σ) ρ i j)
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
  rw [sum_comm]
  rw [mul_sum]
  apply le_trans (b:=∑ π, w π * (order N * price k * (Top π p.outside + 1)))
  · apply sum_le_sum
    intro π _
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sample e π _) (a.nn _)
  simp only [mul_left_comm (w _) (order N * price k)]
  exact le_rfl

end Dilute.Route
