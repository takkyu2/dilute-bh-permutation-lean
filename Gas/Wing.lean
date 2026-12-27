module

public import Gas.PathProduct
public import Gas.Halo
public import Gas.Class

/-!
# Two outward intervals with a common face and symmetric outside buffers
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ} {n : ℕ}

def tickSpan (h D : ℝ) := (h/D)^2

def wing (L : ℕ) (hg : 0 ≤ g) (h D : ℝ) (n : ℕ) :=
  two L hg (show 0 ≤ tickSpan h D / n from div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) n

def buffered {Ω : Type} (S : Segment L Ω) := (S.link S).link S

def gapKernel (L N : ℕ) (g β h D : ℝ) := paths L N g (β-8*tickSpan h D)

def outsideW {Ω : Type} [Fintype Ω] (S : Segment L Ω) (U : Raw L N) :=
  S.matrix N * U * S.matrix N

theorem wing_matrix (L N : ℕ) (hg : 0 ≤ g) (h D : ℝ) (n : ℕ) :
    (wing L hg h D n).matrix N = mesh L N g (tickSpan h D) n * mesh L N g (tickSpan h D) n := by
  rw [wing,two_matrix,pow_add]
  rfl

theorem wing_symm (L N : ℕ) (hg : 0 ≤ g) (h D : ℝ) (n : ℕ) :
    ((wing L hg h D n).matrix N)ᵀ = (wing L hg h D n).matrix N := by
  rw [wing_matrix,transpose_mul,mesh_symm]

theorem wing_single (L : ℕ) (hg : 0 ≤ g) (h D : ℝ) (hn : 0 < n) :
    (wing L hg h D n).single (fun _ => 1) = walk L (2*tickSpan h D) := by
  rw [wing,two,Segment.link_single_free,slice_single,← walk_add,← two_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem raw_product_nn {ι : Type} [Fintype ι] {A B : SqR ι}
    (ha : ∀ x y, 0 ≤ A x y) (hb : ∀ x y, 0 ≤ B x y) (x y) : 0 ≤ (A*B) x y :=
  sum_nonneg fun _ _ => mul_nonneg (ha _ _) (hb _ _)

namespace Bulk
variable (a : Bulk L N g β h D)
include a

theorem span_pos : 0 < tickSpan h D := sq_pos_of_pos (div_pos a.hp a.d0)

theorem span_min : 250000 ≤ tickSpan h D := by
  have hd := a.d0
  have he : D ≤ h/D := (le_div_iff₀ hd).mpr (by rw [← sq];exact a.large (by decide))
  exact le_trans (by norm_num : (250000:ℝ) ≤ 1000000^2)
    (pow_le_pow_left₀ (by norm_num) (a.big.trans he) _)

theorem span_cap : 16 * tickSpan h D ≤ h^2 := by
  have hd := a.d0
  have ht := a.hp
  unfold tickSpan
  field_simp
  nlinarith only [a.big]

theorem span_time : 16 * tickSpan h D ≤ β := by
  have hd := a.d0
  unfold tickSpan
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a.big (mul_nonneg hd.le a.warm.le),a.time,
    mul_pos hd a.warm]

theorem gap_pos : 0 < β-8*tickSpan h D := by linarith only [a.span_time,a.span_pos]

theorem gap_nn (X Y : Config L N) : 0 ≤ gapKernel L N g β h D X Y :=
  (paths_sub a.coupling.le a.gap_pos.le).pos _ _

theorem gap_labels : uniformLabels (gapKernel L N g β h D) :=
  paths_relabel a.coupling.le a.gap_pos

theorem wing_limit (j : ℕ) :
    MatLimit (fun n => (wing L a.coupling.le h D n).matrix j) (paths L j g (2*tickSpan h D)) := by
  have hm : MatLimit (mesh L j g (tickSpan h D)) (paths L j g (tickSpan h D)) :=
    mesh_limit a.coupling.le a.span_pos
  simp only [wing_matrix,two_mul,paths_add]
  exact hm.mul hm

theorem buffered_window :
    WindowFilms L N g β (6*tickSpan h D) _ (fun n => buffered (wing L a.coupling.le h D n))
      (fun n => gapKernel L N g β h D * (wing L a.coupling.le h D n).matrix N) where
  nonneg _ := raw_product_nn a.gap_nn (Segment.matrix_nn _)
  inside j := by
    simp only [buffered,Segment.link_matrix]
    have he := a.wing_limit j
    convert (he.mul he).mul he using 1
    rw [← paths_add,← paths_add];congr 1;ring
  outside := by
    convert (MatLimit.const (gapKernel L N g β h D)).mul (a.wing_limit N) using 1
    rw [gapKernel,← paths_add];congr 1;ring
  left := mul_nonneg (by norm_num) a.span_pos.le
  right := by linarith only [a.span_pos,a.span_time]

end Bulk

end Dilute
