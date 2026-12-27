module

public import Gas.ClassMean

/-!
# Cycle lengths seen from a uniformly chosen name
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {π : Perm N} {x y : Fin N}

def orbit (π : Perm N) (x : Fin N) := univ.filter (π.SameCycle x)
def len (π : Perm N) (x : Fin N) := (orbit π x).card

@[simp] theorem mem_orbit : y ∈ orbit π x ↔ π.SameCycle x y := by simp [orbit]

theorem orbit_self (π : Perm N) (x : Fin N) : x ∈ orbit π x :=
  mem_orbit.mpr .rfl

theorem len_pos (π : Perm N) (x : Fin N) : 0 < len π x :=
  card_pos.mpr ⟨x,orbit_self π x⟩

theorem orbit_eq (h : π.SameCycle x y) : orbit π x = orbit π y := by
  ext z;rw [mem_orbit,mem_orbit];exact ⟨h.symm.trans,h.trans⟩

theorem len_eq (h : π.SameCycle x y) : len π x = len π y := congrArg card (orbit_eq h)

theorem orbit_fixed (h : π x = x) : orbit π x = {x} := by
  ext y
  rw [mem_orbit,mem_singleton]
  refine ⟨fun hy => ?_,fun he => he ▸ Equiv.Perm.SameCycle.rfl⟩
  obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π hy
  clear hy
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,h]

theorem orbit_move (h : π x ≠ x) : orbit π x = (π.cycleOf x).support := by
  ext y;rw [mem_orbit,Equiv.Perm.mem_support_cycleOf_iff' h]

theorem along_injective (h : k ≤ len π x) :
    Function.Injective fun i : Fin k => (π ^ i.val) x := by
  intro i j hij
  by_cases he : π x = x
  · rw [len,orbit_fixed he,card_singleton] at h;omega
  rw [len,orbit_move he] at h
  exact Fin.ext ((π.isCycleOn_support_cycleOf x).injOn_pow_apply
    ((Equiv.Perm.mem_support_cycleOf_iff' he).mpr .rfl)
    (i.isLt.trans_le h) (j.isLt.trans_le h) hij)

def cycleCensus (M : Shape) (f : ℕ → ℝ) := (M.map fun j => j*f j).sum

theorem cycleCensus_cons (M : Shape) (j : ℕ) (f : ℕ → ℝ) :
    cycleCensus (j ::ₘ M) f = j*f j + cycleCensus M f := by simp [cycleCensus]

theorem cycleCensus_add (M U : Shape) (f : ℕ → ℝ) :
    cycleCensus (M+U) f = cycleCensus M f + cycleCensus U f := by simp [cycleCensus]

theorem cycleCensus_perm (π : Perm N) (f : ℕ → ℝ) :
    cycleCensus (profile π) f = ∑ x, f (len π x) := by
  have h (c : Perm N) (hc : c ∈ π.cycleFactorsFinset) :
      (∑ x ∈ π.support with π.cycleOf x = c, f (len π x)) =
      (c.support.card:ℝ) * f c.support.card := by
    have he : (π.support.filter fun x => π.cycleOf x = c) = c.support := by
      ext x
      rw [mem_filter,eq_comm,Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc]
      exact and_iff_right_of_imp (fun ht => Equiv.Perm.mem_cycleFactorsFinset_support_le hc ht)
    rw [he]
    have hlen (x : Fin N) (hx : x ∈ c.support) : len π x = c.support.card := by
      have hx' := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
      rw [len,orbit_move (Equiv.Perm.mem_support.mp hx'),← Equiv.Perm.cycle_is_cycleOf hx hc]
    rw [sum_congr (s₁ := c.support) rfl (fun x hx => congrArg f (hlen x hx)),sum_const,nsmul_eq_mul]
  have he (x : Fin N) (hx : x ∈ π.supportᶜ) : len π x = 1 := by
    rw [len,orbit_fixed (by simpa [Equiv.Perm.mem_support] using hx),card_singleton]
  rw [← sum_add_sum_compl π.support,← sum_fiberwise_of_maps_to (g := π.cycleOf)
    (t := π.cycleFactorsFinset) (fun _ hx => Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx),
    sum_congr rfl h,sum_congr (s₁ := π.supportᶜ) rfl (fun x hx => congrArg f (he x hx)),
    sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,profile_eq,cycleCensus_add,π.sum_cycleType]
  simp only [cycleCensus,Equiv.Perm.cycleType_def,Multiset.map_map,sum_map_val,
    Function.comp_apply,Multiset.map_replicate,Multiset.sum_replicate,Nat.cast_one,one_mul,
    nsmul_eq_mul]

end Dilute
