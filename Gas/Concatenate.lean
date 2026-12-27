module

public import Gas.UniformShort
public import Gas.Marked

/-!
# Disjoint permutations, prescribed closed events and free weights
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {π : Perm N} {σ : Perm k} {p : Perm N → ℝ}

def slotsOf (hk : k ≤ N) : Slots N k :=
  Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hk])

theorem len_intertwine {e : Fin k → Fin N} (hi : Function.Injective e)
    (h : ∀ i, π (e i) = e (σ i)) (i : Fin k) : len π (e i) = len σ i := by
  have he (n : ℕ) : (π^n) (e i) = e ((σ^n) i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' σ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,h]
  have hu : orbit π (e i) = (orbit σ i).image e := by
    ext x
    rw [mem_orbit,mem_image]
    constructor
    · intro hx
      obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π hx
      exact ⟨_,mem_orbit.mpr (orbit_pow σ i n),(he n).symm⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ (mem_orbit.mp hy)
    rw [← he];exact orbit_pow _ _ _
  rw [len,len,hu,card_image_of_injective _ hi]

variable (e : Slots N k) (σ : Perm k) (τ : Perm (N-k))

theorem profile_joined : profile (joined e σ τ) = profile σ + profile τ := by
  apply cycleCensus_ext (profile_pos _) (positive_add.mpr ⟨profile_pos _,profile_pos _⟩)
  intro f
  have h1 := len_intertwine (π := joined e σ τ) (σ := σ) (e := fun i => e (.inl i))
    (e.injective.comp Sum.inl_injective) (joined_left e σ τ)
  have h2 := len_intertwine (π := joined e σ τ) (σ := τ) (e := fun i => e (.inr i))
    (e.injective.comp Sum.inr_injective) (joined_right e σ τ)
  rw [cycleCensus_add,cycleCensus_perm,cycleCensus_perm,cycleCensus_perm,← Equiv.sum_comp e,
    Fintype.sum_sum_type]
  simp only [h1,h2]

theorem prescribed_sum (p : Perm N → ℝ) :
    hit p (prescribed e σ) = ∑ τ, p (joined e σ τ) := by
  rw [hit,← sum_filter]
  have he : univ.filter (prescribed e σ) = univ.image (joined e σ) := by
    ext π
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨extension_exists e σ π,by rintro ⟨τ,rfl⟩;exact joined_left e σ τ⟩
  rw [he,sum_image (extension_unique e σ).injOn]

theorem Central.insert (hp : Central p) :
    E (N-k) (fun U => density p (profile σ + U)) = named p e σ := by
  apply mul_left_cancel₀ (order_pos (N-k)).ne'
  rw [← profile_sum_eq,named,prescribed_sum,falling,← mul_assoc,mul_div_cancel₀ _
    (order_pos (N-k)).ne',mul_sum]
  exact sum_congr rfl fun τ _ => by rw [← profile_joined e,hp.evaluate]

theorem free_joined (L : ℕ) {t : ℝ} (ht : 0 < t) :
    mass L 0 t (joined e σ τ) = mass L 0 t σ * mass L 0 t τ := by
  simp only [mass_eq,paths_free ht,liftAll,tens,of_apply,Function.comp_apply]
  rw [← sum_split e (fun X => ∏ i, walk L t (X i) (X (σ i)))
    (fun Y => ∏ i, walk L t (Y i) (Y (τ i)))]
  refine sum_congr rfl fun X _ => ?_
  rw [← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp only [tags,rest,Function.comp_apply,joined_left,joined_right]

end Dilute
