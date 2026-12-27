module

public import Gas.ZTelescope

/-!
# An exact random subset with uniformly positive conditional odds
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

variable [Fintype ι] [Fintype Ω]
namespace GasData
variable (a : GasData ι Ω) {d e : ι → Ω → ℝ}

def term (T : Finset ι) := a.b^T.card * a.Z a.top (a.I \ T)

def normal := partition a.c a.top a.I

theorem total_term : (∑ T ∈ a.I.powerset, a.term T) = a.normal :=
  offset_inverse a.b (partition a.c a.top) a.I

variable [Nonempty Ω]

theorem term_pos (T : Finset ι) : 0 < a.term T :=
  mul_pos (pow_pos a.bp _) ((a.stable _).pos (a.initial.reduce sdiff_subset))

theorem normal_pos : 0 < a.normal := by
  rw [← a.total_term]
  exact sum_pos (fun T _ => a.term_pos T) ⟨∅,mem_powerset.mpr (empty_subset _)⟩

def law : Law (Finset ι) where
  pm T := if T ⊆ a.I then a.term T / a.normal else 0
  nn T := by split;exact (div_pos (a.term_pos _) a.normal_pos).le
             exact le_rfl
  mass := by
    rw [← sum_filter,show univ.filter (fun T => T ⊆ a.I) = a.I.powerset by
      ext T; simp,← sum_div,a.total_term,div_self a.normal_pos.ne']

theorem law_avg (f : Finset ι → ℝ) :
    a.law.avg f = (∑ T ∈ a.I.powerset, f T * a.term T) / a.normal := by
  simp only [law,Law.avg,mul_ite,mul_zero,← mul_div_assoc,← sum_filter,← sum_div]
  rw [show univ.filter (fun T => T ⊆ a.I) = a.I.powerset by ext T; simp]

theorem law_support (hp : 0 < a.law.pm T) : T ⊆ a.I := by
  by_contra h
  simp [law,h] at hp

theorem odds (hi : i ∈ a.I) (ht : i ∉ T) : a.b * a.term T ≤ a.C * a.term (insert i T) := by
  have hv := a.initial.reduce (sdiff_subset (s:=a.I) (t:=T))
  have hu := (a.stable _).high hv i (mem_sdiff.mpr ⟨hi,ht⟩)
  have he : a.I \ insert i T = (a.I \ T).erase i := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    tauto
  rw [term,term,he,card_insert_of_notMem ht,pow_succ]
  have hp := a.bp
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ a.b * a.b^T.card by positivity)).trans_eq (by ring))

def rate := a.b / (a.b + a.C)

omit [Nonempty Ω] [Fintype ι] in
theorem rate_pos : 0 < a.rate := div_pos a.bp (add_pos a.bp a.cap)
omit [Nonempty Ω] [Fintype ι] in
theorem rate_le : a.rate ≤ 1 := (div_le_one (add_pos a.bp a.cap)).mpr
  (le_add_of_nonneg_right a.cap.le)

theorem hit (hi : i ∈ a.I) (f : Finset ι → ℝ) (hf : ∀ T, 0 ≤ f T)
    (hs : ∀ T, f (insert i T) = f T) :
    a.rate * a.law.avg f ≤ a.law.avg (fun T => f T * flag (i ∈ T)) := by
  rw [a.law_avg,a.law_avg,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ a.normal_pos.le
  have h := notMem_erase i a.I
  conv_lhs => arg 2;arg 1;rw [← insert_erase hi]
  conv_rhs => arg 1;rw [← insert_erase hi]
  rw [sum_powerset_insert h,sum_powerset_insert h,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro T ht
  have hh : i ∉ T := fun g => h (mem_powerset.mp ht g)
  simp only [hs,flag,hh,mem_insert_self,ite_true,ite_false,mul_one,mul_zero,zero_mul,zero_add]
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (add_pos a.bp a.cap)]
  linarith only [mul_le_mul_of_nonneg_left (a.odds hi hh) (hf T)]

end GasData
end Marks

end Dilute
