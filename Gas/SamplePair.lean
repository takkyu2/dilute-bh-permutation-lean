module

public import Gas.SampleCycles
public import Gas.Join

/-!
# The two-name observable from uniform tags, and exchangeability of all off-diagonal pairs
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {N k : ℕ}

def sameProb (p : Perm N → ℝ) (i j : Fin N) := ∑ π, if π.SameCycle i j then p π else 0

theorem same_integral (p : Perm N → ℝ) (i j : Fin N) :
    (∑ π, flag (π.SameCycle i j) * p π) = sameProb p i j := by
  simp only [sameProb,flag,ite_mul,one_mul,zero_mul]

theorem same_half {i j : Fin N} (ne : i ≠ j) : sameProb (equally N) i j = 1/2 := by
  let s := Equiv.swap i j
  let f := fun π : Perm N => if π.SameCycle i j then equally N π else 0
  have h (π : Perm N) : f π + f (π*s) = equally N π := by
    by_cases he : π.SameCycle i j
    · simp [f,s,he,split_cycle he ne]
    simp [f,s,he,joins he,equally]
  have hh := sum_congr (s₁:=univ) rfl fun π _ => h π
  rw [sum_add_distrib,show (∑ π, f (π*s)) = ∑ π, f π from Equiv.sum_comp (Equiv.mulRight s) f,
    equally_sum] at hh
  change (∑ π, f π) = _
  linarith

theorem Sample.pair_estimate (p : Perm N → ℝ) (e : Fin k ↪ Fin N) {i j : Fin k} (ne : i ≠ j) :
    |sameProb p (e i) (e j) - 1/2| ≤ 2*tv (deletedLaw p e) (equally k) := by
  let f := fun σ : Perm k => flag (σ.SameCycle i j)
  have hh := Sample.compare p e f (fun _ => by
    rw [abs_of_nonneg (flag_nn _)];exact flag_le _)
  have he : (∑ σ, equally k σ * f σ) = 1/2 := by
    simp only [mul_comm (equally k _),f,same_integral,same_half ne]
  rw [he] at hh
  simp only [f,induces_same (restrict_ok e _) i j,same_integral] at hh
  exact hh

theorem Mesoscopic.pair {L N : ℕ → ℕ} {g T h : ℕ → ℝ} (a : Mesoscopic L N g T h)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i j : Fin (N n), i ≠ j →
      |sameProb (lawAt (L n) (N n) (g n) (T n)) i j - 1/2| < ε := by
  filter_upwards [a.tags 2 (half_pos hε)] with n hn
  intro i j hij
  let e : Fin 2 ↪ Fin (N n) := ⟨![i,j],by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hij,hij.symm]⟩
  exact lt_of_le_of_lt (Sample.pair_estimate _ e (by decide : (0:Fin 2) ≠ 1))
    (by linarith only [hn e])

variable {p : Perm N → ℝ}

theorem Central.pair (hp : Central p) (σ : Perm N) (i j : Fin N) :
    sameProb p (σ i) (σ j) = sameProb p i j := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft σ |>.trans (Equiv.mulRight σ⁻¹)) _ _ fun π => ?_
  have hc : IsConj π (σ*π*σ⁻¹) := isConj_iff.mpr ⟨σ,rfl⟩
  simp [Equiv.Perm.sameCycle_conj,hp hc]

theorem Central.pair_eq (hp : Central p) {i j x y : Fin N} (h : i ≠ j) (g : x ≠ y) :
    sameProb p i j = sameProb p x y := by
  let σ := Equiv.swap i x
  have he : σ i = x := Equiv.swap_apply_left _ _
  have hn : x ≠ σ j := he ▸ σ.injective.ne h
  rw [← hp.pair σ i j,he,← hp.pair (Equiv.swap (σ j) y) x (σ j),
    Equiv.swap_apply_of_ne_of_ne hn g,Equiv.swap_apply_left]

end Dilute
