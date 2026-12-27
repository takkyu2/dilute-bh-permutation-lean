module

public import Gas.CycleLen
public import Gas.Aligned

/-!
# Finding two orbits of prescribed lengths and building aligned switches
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {j a b : ℕ} {π : Perm N} {M U : Shape} {x y : Fin N}

def indicator (j : ℕ) (k : ℕ) : ℝ := if k = j then 1 else 0

theorem cycleCensus_indicator (M : Shape) (j : ℕ) :
    cycleCensus M (indicator j) = j * (M.count j:ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp [cycleCensus]
  | cons i M ih =>
    rw [cycleCensus_cons,ih,Multiset.count_cons]
    by_cases hi : j = i
    · subst i;simp [indicator];ring
    simp [indicator,hi,Ne.symm hi]

theorem cycleCensus_ext (hm : positive M) (hu : positive U)
    (h : ∀ f, cycleCensus M f = cycleCensus U f) : M = U := by
  refine Multiset.ext.mpr fun j => ?_
  by_cases hj : 0 < j
  · have he := h (indicator j)
    rw [cycleCensus_indicator,cycleCensus_indicator] at he
    exact_mod_cast mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hj).ne' he
  rw [Multiset.count_eq_zero.mpr (fun t => hj (hm _ t)),
    Multiset.count_eq_zero.mpr (fun t => hj (hu _ t))]

theorem cycleCensus_find {I : Finset (Fin N)} (hj : 0 < j) (h : ∀ f,
    j * f j + cycleCensus M f = ∑ i ∈ I, f (len π i)) : ∃ i ∈ I, len π i = j := by
  by_contra! hn
  have he := h (indicator j)
  rw [cycleCensus_indicator,sum_eq_zero (f := fun i => indicator j (len π i)) (fun i hi => by simp [indicator,hn i hi])] at he
  have hx : indicator j j = 1 := by simp [indicator]
  rw [hx] at he
  exact (by positivity : (0:ℝ) < j*1+j*(M.count j:ℝ)).ne he.symm

theorem orbit_sum (π : Perm N) (x : Fin N) (f : ℕ → ℝ) :
    (∑ y ∈ orbit π x, f (len π y)) = len π x * f (len π x) := by
  rw [sum_congr (s₁ := orbit π x) rfl (fun y hy =>
    congrArg f (len_eq (mem_orbit.mp hy)).symm),sum_const,nsmul_eq_mul]
  rfl

theorem find_pair (hp : profile π = a ::ₘ b ::ₘ M) :
    ∃ x y, len π x = a ∧ len π y = b ∧ ¬π.SameCycle x y := by
  have h := profile_pos π
  rw [hp,positive_cons,positive_cons] at h
  have ht (f) : a*f a + cycleCensus (b ::ₘ M) f = ∑ i, f (len π i) := by
    rw [← cycleCensus_cons,← hp,cycleCensus_perm]
  obtain ⟨x,_,hx⟩ := cycleCensus_find h.1 ht
  have hu (f) : b*f b + cycleCensus M f = ∑ i ∈ (orbit π x)ᶜ, f (len π i) := by
    have he := ht f
    rw [← sum_add_sum_compl (orbit π x),orbit_sum,hx,cycleCensus_cons] at he
    exact add_left_cancel he
  obtain ⟨y,hy,hy'⟩ := cycleCensus_find h.2.1 hu
  exact ⟨x,y,hx,hy',fun hxy => mem_compl.mp hy (mem_orbit.mpr hxy)⟩

theorem orbit_pow (π : Perm N) (x : Fin N) (n : ℕ) :
    π.SameCycle x ((π^n) x) := by
  exact ⟨(n:ℤ),by rw [zpow_natCast]⟩

theorem aligned_pair (h : ¬π.SameCycle x y) (hx : k ≤ len π x) (hy : k ≤ len π y) (hk : 0 < k) :
    ∃ J : Fin k → Switch N, Aligned π J ∧ (J ⟨0,hk⟩).flip = Equiv.swap x y := by
  have he (i j : Fin k) : (π^i.val) x ≠ (π^j.val) y := by
    intro hi
    exact h ((orbit_pow π x i.val).trans (by rw [hi];exact (orbit_pow π y j.val).symm))
  let J (i : Fin k) : Switch N := ⟨(π^i.val) x,(π^i.val) y,he i i⟩
  refine ⟨J,⟨?_,?_⟩,by simp [J,Switch.flip]⟩
  · intro i j hij
    rw [Switch.avoids,Switch.outside,Switch.outside]
    exact ⟨⟨(along_injective hx).ne hij.symm,he j i⟩,(he i j).symm,(along_injective hy).ne hij.symm⟩
  intro i j hj
  simp only [J,Switch.flip,Equiv.mul_swap_eq_swap_mul π,hj,pow_succ',Equiv.Perm.mul_apply]

end Dilute
