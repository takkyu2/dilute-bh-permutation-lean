module

public import Gas.Cold
public import Gas.Specified

/-!
# A finite-dimensional event sees at most one exchange per input name
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {q δ : ℝ} {p F : Perm N → ℝ}

def hit (p : Perm N → ℝ) (f : Perm N → Prop) := ∑ π, if f π then p π else 0
def shiftedHit (p : Perm N → ℝ) (f : Perm N → Prop) (τ : Perm N) := hit p (fun π => f (π*τ))

theorem swing_indicator (h : Prop) (q x y : ℝ) :
    swing q (if h then x else 0) (if h then y else 0) ≤ swing q x y := by
  by_cases hh : h
  · simp [hh]
  simp only [hh,ite_false]
  exact (le_of_eq (by simp [swing] : swing q 0 0 = 0)).trans (swing.nn _ _ _)

theorem shiftedHit_step (s : Switch N) (hv : violation s q p ≤ δ) (f : Perm N → Prop) (τ : Perm N) :
    |shiftedHit p f τ - shiftedHit p f (s.flip*τ)| ≤
      q * (shiftedHit p f τ + shiftedHit p f (s.flip*τ)) + δ := by
  have he : shiftedHit p f (s.flip*τ) = ∑ π, if f (π*τ) then p (π*s.flip) else 0 := by
    refine (Fintype.sum_equiv (Equiv.mulRight s.flip) _ _ fun π => ?_).symm
    simp only [Equiv.coe_mulRight]
    simp only [show π*s.flip*(s.flip*τ) = π*τ by rw [← mul_assoc,mul_assoc π s.flip s.flip,s.twice,mul_one]]
  refine (swing.base _ _ _).trans (add_le_add_right ?_ _)
  rw [he]
  exact (swing.sum q _ _).trans ((sum_le_sum fun _ _ => swing_indicator _ _ _ _).trans hv)

theorem shiftedHit_average (hp : ∑ π, p π = 1) (f : Perm N → Prop) :
    ∑ τ, shiftedHit p f τ = ((univ.filter f).card : ℝ) := by
  unfold shiftedHit hit
  rw [sum_comm]
  have h (π : Perm N) : (∑ τ : Perm N, if f (π*τ) then p π else 0) =
      ((univ.filter f).card : ℝ) * p π := by
    rw [show (∑ τ : Perm N, if f (π*τ) then p π else 0) =
      ∑ τ : Perm N, if f τ then p π else 0 from Equiv.sum_comp (Equiv.mulLeft π)
        (fun τ => if f τ then p π else 0),← sum_filter,sum_const,nsmul_eq_mul]
  simp only [h,← mul_sum,hp,mul_one]

def differs (x : Fin k → Fin N) (τ σ : Perm N) :=
  univ.filter fun i => τ (x i) ≠ σ (x i)

theorem diameter (x : Fin k → Fin N)
    (hf : ∀ τ σ : Perm N, (∀ i, τ (x i) = σ (x i)) → F τ = F σ)
    (hd : 0 ≤ δ) (h : ∀ (s : Switch N) τ, |F τ - F (s.flip*τ)| ≤ δ) (τ σ : Perm N) :
    |F τ - F σ| ≤ k * δ := by
  have he (m : ℕ) (υ : Perm N) (hm : (differs x υ σ).card ≤ m) : |F υ - F σ| ≤ m * δ := by
    induction m generalizing υ with
    | zero =>
      have hh : ∀ i, υ (x i) = σ (x i) := by
        simpa [differs,filter_eq_empty_iff] using (card_eq_zero.mp (Nat.eq_zero_of_le_zero hm))
      rw [hf υ σ hh,sub_self,abs_zero,Nat.cast_zero,zero_mul]
    | succ m ih =>
      by_cases hh : ∀ i, υ (x i) = σ (x i)
      · rw [hf υ σ hh,sub_self,abs_zero];positivity
      push Not at hh
      obtain ⟨i,hi⟩ := hh
      let s : Switch N := ⟨υ (x i),σ (x i),hi⟩
      have hl : differs x (s.flip*υ) σ ⊂ differs x υ σ := by
        constructor
        · intro j hj
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          intro hj'
          have hn : υ (x j) ≠ s.i := fun e => hi (by
            have := υ.injective (show υ (x j) = υ (x i) from e)
            rwa [this] at hj')
          have hn' : υ (x j) ≠ s.j := fun e => hn (congrArg υ (σ.injective (hj'.symm.trans e)))
          exact (mem_filter.mp hj).2 ((s.fixed (s.outside.mpr ⟨hn,hn'⟩)).trans hj')
        intro hs
        have hh := hs (show i ∈ differs x υ σ by simp [differs,hi])
        exact (mem_filter.mp hh).2 (show s.flip s.i = s.j from s.first)
      have ht : (differs x (s.flip*υ) σ).card ≤ m := by
        have := card_lt_card hl;omega
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add (h s υ) (ih _ ht))
  exact he k τ (by simpa using card_le_univ (differs x τ σ))

end Dilute
