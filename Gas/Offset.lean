module

public import Gas.TrialTail

/-!
# The inverse binomial transform on subsets
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

def offset (b : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :=
  ∑ T ∈ S.powerset, b^T.card * f (S \ T)

theorem offset_empty (b : ℝ) (f : Finset ι → ℝ) : offset b f ∅ = f ∅ := by simp [offset]

theorem offset_congr (b : ℝ) {f g : Finset ι → ℝ} (h : ∀ T ⊆ S, f T = g T) :
    offset b f S = offset b g S :=
  sum_congr rfl fun _ _ => congrArg (_ * ·) (h _ sdiff_subset)

theorem skip (hi : i ∉ S) (T : Finset ι) :
    insert i S \ insert i T = S \ T := by
  apply Finset.ext
  intro j
  simp only [Finset.mem_sdiff,Finset.mem_insert]
  grind

theorem offset_insert (hi : i ∉ S) (b : ℝ) (f : Finset ι → ℝ) :
    offset b f (insert i S) = b * offset b f S + offset b (fun T => f (insert i T)) S := by
  unfold offset
  rw [sum_powerset_insert hi,add_comm,mul_sum]
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro T ht
    rw [skip hi,card_insert_of_notMem (show i ∉ T from fun h => hi (mem_powerset.mp ht h)),pow_succ]
    ring
  intro T ht
  have h : i ∉ T := fun h => hi (mem_powerset.mp ht h)
  rw [insert_sdiff_of_notMem _ h]

theorem offset_affine (b t : ℝ) (f g : Finset ι → ℝ) (S : Finset ι) :
    offset b (fun T => t * f T + g T) S = t * offset b f S + offset b g S := by
  simp only [offset,mul_add,sum_add_distrib,mul_sum,mul_left_comm t]

theorem offset_sum [Fintype Ω] (b : ℝ) (d : Ω → ℝ)
    (f : Ω → Finset ι → ℝ) (S : Finset ι) :
    offset b (fun T => ∑ x, d x * f x T) S = ∑ x, d x * offset b (f x) S := by
  simp only [offset,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem offset_inverse (b : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :
    offset b (offset (-b) f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [offset_empty]
  | @insert i S hi ih =>
    rw [offset_insert hi]
    have he : offset b (fun T => offset (-b) f (insert i T)) S =
        offset b (fun T => -b * offset (-b) f T + offset (-b) (fun U => f (insert i U)) T) S :=
      offset_congr b fun T ht => offset_insert (fun h => hi (ht h)) _ _
    rw [he,offset_affine,ih,ih]
    ring

end Marks

end Dilute
