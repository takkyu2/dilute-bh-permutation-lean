module

public import Gas.Shares

/-!
# Mean square error of every empirical cycle profile under any central law
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k m : ℕ} {δ ε : ℝ}
namespace Sample
variable {e : Fin k ↪ Fin N} {π : Perm N} {σ : Perm k}

variable {p : Law (Perm N)} {r : ℝ}

def Homogeneous (p : Law (Perm N)) (r : ℝ) : Prop :=
  ∀ i j, p.avg (fun π => flag (π.SameCycle i j)) = r + (1-r)*flag (i = j)

theorem homogeneous (hp : Central p.pm) : ∃ r ∈ Set.Icc (0:ℝ) 1, Homogeneous p r := by
  have hex : ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ i j, i ≠ j → sameProb p.pm i j = r := by
    by_cases h : ∃ i j : Fin N, i ≠ j
    · obtain ⟨x,y,hxy⟩ := h
      refine ⟨sameProb p.pm x y,?_,fun _ _ h => hp.pair_eq h hxy⟩
      rw [← same_integral]
      change p.avg _ ∈ _
      exact ⟨p.nonneg fun _ => flag_nn _,(p.mono (k:=fun _ => 1) fun _ => flag_le _).trans_eq
        (p.const _)⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun i j he => (h ⟨i,j,he⟩).elim⟩
  obtain ⟨r,hr,hh⟩ := hex
  refine ⟨r,hr,?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [flag,Equiv.Perm.SameCycle.rfl,Law.const]
  rw [Law.avg,same_integral,hh i j h]
  simp [flag,h]

theorem covariance (a : Homogeneous p r) (e : Fin k ↪ Fin N) (f : Fin m ↪ Fin N)
    (hk : 0 < k) (hm : 0 < m) :
    p.avg (fun π => ∑ v, share (orbit π ∘ e) v * share (orbit π ∘ f) v) =
      r + (1-r)*((∑ i, ∑ j, flag (e i = f j)) * (k:ℝ)⁻¹ * (m:ℝ)⁻¹) := by
  have he (i j) : p.avg (fun π => flag ((orbit π ∘ e) i = (orbit π ∘ f) j)) =
      r + (1-r)*flag (e i = f j) := by
    simp only [Function.comp_apply,← words _ _ _,a _ _]
  simp only [share_product,Law.mul,Law.sum,he,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have h0 : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h1 : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  field_simp

theorem variance_term (a : Homogeneous p r) (e : Fin k ↪ Fin N) (hk : 0 < k) :
    p.avg (fun π => ∑ v, share (orbit π ∘ e) v ^ 2) = r + (1-r)*(k:ℝ)⁻¹ := by
  have he (i) : (∑ j, flag (e i = e j)) = 1 := by simp [flag,e.injective.eq_iff]
  have hh := covariance a e e hk hk
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne',one_mul,← sq] at hh
  exact hh

def squareError (e : Fin k ↪ Fin N) (π : Perm N) :=
  ∑ v, (share (orbit π ∘ e) v - share (orbit π) v)^2

theorem variance_exact (a : Homogeneous p r) (e : Fin k ↪ Fin N) (hk : 0 < k) (hn : 0 < N) :
    p.avg (squareError e) = (1-r)*((k:ℝ)⁻¹ - (N:ℝ)⁻¹) := by
  have hh := covariance a e (Function.Embedding.refl _) hk hn
  have h1 (i) : (∑ j, flag (e i = j)) = 1 := by
    rw [sum_eq_single_of_mem (e i) (mem_univ _) (fun _ _ h => by simp [flag,h.symm])]
    simp [flag]
  have h2 := variance_term a (Function.Embedding.refl _) hn
  simp only [Function.Embedding.refl_apply,Function.Embedding.coe_refl,Function.comp_id,h1,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne',one_mul] at hh h2
  unfold squareError
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    Law.add,Law.sub,Law.smul]
  linarith only [hh,h2,variance_term a e hk]

theorem variance (hp : Central p.pm) (e : Fin k ↪ Fin N) (hk : 0 < k) (hn : 0 < N) :
    p.avg (squareError e) ≤ (k:ℝ)⁻¹ := by
  obtain ⟨r,hr,a⟩ := homogeneous hp
  rw [variance_exact a e hk hn]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (sub_nonneg.mpr hr.2)).trans (mul_le_of_le_one_left (by positivity) (sub_le_self _ hr.1))

end Sample

end Dilute
