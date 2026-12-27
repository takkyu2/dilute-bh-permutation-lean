module

public import Gas.Repulsive
public import Gas.Offset

/-!
# A signed residual integral and its one-site difference
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

variable [Fintype ι] [Fintype Ω] {c : Ω → Ω → ℝ} {d e : ι → Ω → ℝ} {b : ℝ}

def partialZ (c : Ω → Ω → ℝ) (b : ℝ) (d : ι → Ω → ℝ) :=
  offset (-b) (partition c d)

theorem partial_congr (c : Ω → Ω → ℝ) (b : ℝ) (hd : ∀ i ∈ S, d i = e i) :
    partialZ c b d S = partialZ c b e S :=
  offset_congr _ fun _ h => partition_congr _ fun i hi => hd i (h hi)

theorem partial_empty [Nonempty Ω] (c : Ω → Ω → ℝ) (b : ℝ) (d : ι → Ω → ℝ) :
    partialZ c b d ∅ = 1 := by
  rw [partialZ,offset_empty,partition_empty]

theorem partial_insert (hc : ∀ x y, c x y = c y x) (hi : i ∉ S)
    (b : ℝ) (d : ι → Ω → ℝ) :
    partialZ c b d (insert i S) = -b*partialZ c b d S +
      ∑ x, d i x * partialZ c b (addPath c d x) S := by
  unfold partialZ
  rw [offset_insert hi,← offset_sum _ _ (fun x => partition c (addPath c d x))]
  exact congrArg (_ + ·) (offset_congr _ fun T h =>
    partition_insert hc (fun h' => hi (h h')) d)

theorem partial_diff (hc : ∀ x y, c x y = c y x) (hi : i ∈ S)
    (h : ∀ j ∈ S.erase i, d j = e j) (b : ℝ) :
    partialZ c b d S - partialZ c b e S =
      ∑ x, (d i x - e i x) * partialZ c b (addPath c d x) (S.erase i) := by
  conv_lhs => rw [← insert_erase hi,partial_insert hc (notMem_erase _ _),
    partial_insert hc (notMem_erase _ _)]
  have hu (x) : partialZ c b (addPath c d x) (S.erase i) =
      partialZ c b (addPath c e x) (S.erase i) :=
    partial_congr _ _ fun j hj => by funext y;rw [addPath,addPath,h j hj]
  simp only [partial_congr c b h,hu,add_sub_add_left_eq_sub,sub_mul,sum_sub_distrib]

end Marks

end Dilute
