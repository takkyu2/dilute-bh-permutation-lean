module

public import Gas.Census

/-!
# Joining two disjoint orbits changes exactly their two lengths
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {π : Perm N} {x y z u v : Fin N} {M : Shape} {a b : ℕ}

theorem propagate {P : Fin N → Prop} (h : ∀ x, P (π x) ↔ P x)
    (hx : P x) (he : π.SameCycle x y) : P y := by
  obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π he
  clear he
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h];exact ih

theorem swap_induct {P : Fin N → Prop} (h : ∀ x, P (π x) ↔ P x) (hxy : P x ↔ P y)
    (hu : P u) (he : (π*Equiv.swap x y).SameCycle u v) : P v := by
  refine propagate ?_ hu he
  intro t
  rw [Equiv.Perm.mul_apply,h]
  by_cases ht : t = x
  · rw [ht,Equiv.swap_apply_left];exact hxy.symm
  by_cases ht' : t = y
  · rw [ht',Equiv.swap_apply_right];exact hxy
  rw [Equiv.swap_apply_of_ne_of_ne ht ht']

theorem joined_refines (h : ¬π.SameCycle x y) (he : π.SameCycle u v) :
    (π * Equiv.swap x y).SameCycle u v := by
  let σ := π * Equiv.swap x y
  have hil : ∀ z, σ.SameCycle z (π z) := by
    intro z
    have ha : σ.SameCycle (Equiv.swap x y z) (π z) := by
      simpa [σ] using (show σ.SameCycle (Equiv.swap x y z) (σ (Equiv.swap x y z)) from
        Equiv.Perm.SameCycle.rfl.apply_right)
    by_cases ht : z = x
    · subst z;rw [Equiv.swap_apply_left] at ha;exact (joins h).trans ha
    by_cases ht' : z = y
    · subst z;rw [Equiv.swap_apply_right] at ha;exact (joins h).symm.trans ha
    rwa [Equiv.swap_apply_of_ne_of_ne ht ht'] at ha
  exact propagate (P := σ.SameCycle u)
    (fun t => ⟨fun ht => ht.trans (hil t).symm,fun ht => ht.trans (hil t)⟩) .rfl he

theorem joined_orbit (h : ¬π.SameCycle x y) :
    orbit (π*Equiv.swap x y) x = orbit π x ∪ orbit π y := by
  ext z
  rw [mem_union,mem_orbit,mem_orbit,mem_orbit]
  constructor
  · intro hz
    exact swap_induct (P := fun t => π.SameCycle x t ∨ π.SameCycle y t)
      (fun _ => by simp) ⟨fun _ => .inr .rfl,fun _ => .inl .rfl⟩ (.inl .rfl) hz
  rintro (hz|hz)
  · exact joined_refines h hz
  exact (joins h).trans (joined_refines h hz)

theorem other_orbit (h : ¬π.SameCycle x y) (hz : z ∈ (orbit π x ∪ orbit π y)ᶜ) :
    orbit (π*Equiv.swap x y) z = orbit π z := by
  simp only [mem_compl,mem_union,mem_orbit,not_or] at hz
  ext u
  rw [mem_orbit,mem_orbit]
  refine ⟨fun hu => ?_,joined_refines h⟩
  exact swap_induct (P := π.SameCycle z) (fun _ => by simp)
    ⟨fun he => False.elim (hz.1 he.symm),fun he => False.elim (hz.2 he.symm)⟩ .rfl hu

theorem profile_join (h : ¬π.SameCycle x y)
    (hp : profile π = len π x ::ₘ len π y ::ₘ M) :
    profile (π * Equiv.swap x y) = (len π x + len π y) ::ₘ M := by
  have hh := profile_pos π
  rw [hp,positive_cons,positive_cons] at hh
  have hd : Disjoint (orbit π x) (orbit π y) :=
    disjoint_left.mpr fun _ ht hu => h ((mem_orbit.mp ht).trans (mem_orbit.mp hu).symm)
  have hl : len (π*Equiv.swap x y) x = len π x + len π y := by
    rw [len,joined_orbit h,card_union_of_disjoint hd];rfl
  apply cycleCensus_ext (profile_pos _) (positive_cons.mpr ⟨by have := len_pos π x;omega,hh.2.2⟩)
  intro f
  have he := cycleCensus_perm π f
  rw [hp,cycleCensus_cons,cycleCensus_cons,← sum_add_sum_compl (orbit π x ∪ orbit π y),
    sum_union hd,orbit_sum,orbit_sum,← add_assoc] at he
  have hu := add_left_cancel he
  rw [cycleCensus_perm,← sum_add_sum_compl (orbit (π*Equiv.swap x y) x),orbit_sum,hl,cycleCensus_cons,
    joined_orbit h,hu]
  exact congrArg (_ + ·) (sum_congr rfl fun z hz => congrArg f (congrArg card (other_orbit h hz)))

theorem merge_exists (hp : profile π = a ::ₘ b ::ₘ M) (ha : a ≤ b) :
    ∃ J : Fin a → Switch N, Aligned π J ∧ ∃ i, profile (π*(J i).flip) = (a+b) ::ₘ M := by
  obtain ⟨x,y,rfl,rfl,h⟩ := find_pair hp
  obtain ⟨J,hj,hi⟩ := aligned_pair h le_rfl ha (len_pos _ _)
  exact ⟨J,hj,_,by rw [hi];exact profile_join h hp⟩

end Dilute
