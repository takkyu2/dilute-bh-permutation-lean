module

public import Gas.CompareSorted

/-!
# The empirical mass of short cycles and its exact uniform expectation
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}
variable {V : Type} [Fintype V] [DecidableEq V] {x : Fin k → V}

def short (J : ℕ) (σ : Perm k) :=
  (∑ i, flag (len σ i ≤ J)) * (k:ℝ)⁻¹

theorem short_bounded (hk : 0 < k) (J : ℕ) (σ : Perm k) : |short J σ| ≤ 1 := by
  have hn : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [short,abs_of_nonneg (mul_nonneg (sum_nonneg fun _ _ => flag_nn _) (inv_pos.mpr hn).le)]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum (fun _ _ => flag_le _)) (inv_pos.mpr hn).le).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,mul_inv_cancel₀ hn.ne']

theorem Coding.short_eq (a : Coding σ x) (J : ℕ) :
    ∑ v, flag (number x v ≤ J) * share x v = short J σ := by
  simp only [share,← mul_assoc,← sum_mul,short]
  congr 1
  rw [← Finset.sum_fiberwise univ x (fun i => flag (len σ i ≤ J))]
  refine sum_congr rfl fun v _ => ?_
  have he (i) (hi : i ∈ univ.filter fun i => x i = v) :
      flag (len σ i ≤ J) = flag (number x v ≤ J) := by rw [← a.size i,(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem short_eq (J : ℕ) (σ : Perm k) :
    short J σ = (∑ j ∈ Icc 1 J, marked j (profile σ)) * (k:ℝ)⁻¹ := by
  have he (j) : marked j (profile σ) = ∑ i, indicator j (len σ i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm σ _)
  simp only [short,he]
  rw [sum_comm (s:=Icc 1 J)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h : 1 ≤ len σ i := len_pos σ i
  simp [indicator,flag,h]

theorem uniform_mean (k : ℕ) (f : Shape → ℝ) :
    ∑ σ : Perm k, equally k σ * f (profile σ) = E k f := by
  unfold equally
  rw [← mul_sum,profile_sum_eq,inv_mul_cancel_left₀ (order_pos _).ne']

theorem short_mean {J : ℕ} (hj : J ≤ k) :
    ∑ σ : Perm k, equally k σ * short J σ = J * (k:ℝ)⁻¹ := by
  have he (j : ℕ) (h : j ∈ Icc 1 J) : E k (fun M => marked j M) = 1 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    simpa only [mul_one,E_const] using marked_insert h1 (h2.trans hj) (fun _ => 1)
  simp only [short_eq,← mul_assoc,← sum_mul]
  rw [uniform_mean k (fun M => ∑ j ∈ Icc 1 J, marked j M),E_sum,sum_congr rfl he]
  simp [Nat.card_Icc]

theorem avg_short (p : Law (Perm N)) (e : Fin k ↪ Fin N) (hk : 0 < k)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    p.avg (fun π => short ⌊δ*k⌋₊ (restrictTo e π)) ≤ δ + 2*tv (deletedLaw p.pm e) (equally k) := by
  have hn : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hj : ⌊δ*k⌋₊ ≤ k := Nat.floor_le_of_le (mul_le_of_le_one_left hn.le hu)
  have hh := compare p.pm e (short ⌊δ*k⌋₊) (short_bounded hk _)
  rw [short_mean hj] at hh
  have hb : (⌊δ*k⌋₊:ℝ) * (k:ℝ)⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv,div_le_iff₀ hn]
    exact Nat.floor_le (mul_pos hd hn).le
  rw [Law.avg]
  linarith only [(abs_le.mp hh).2,hb]

end Sample

end Dilute
