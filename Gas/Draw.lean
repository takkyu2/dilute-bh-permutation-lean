module

public import Gas.MarksCover

/-!
# Changing the order of path, mark and permutation averages
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}
namespace Ready
variable (u : p.Ready z) (q : Cells z.L)

abbrev TagSet (z : Trial D) := Finset (Fin z.N)
abbrev Score (z : Trial D) := z.X → TagSet z → TagSet z → Perm z.N → ℝ

abbrev slice (X : z.X) (T U : TagSet z) := u.jointMass (q.cen ∘ q.x) (q.cen ∘ q.y) X T U
def draw (f : Score z) :=
  ∑ X, ∑ T, ∑ U, ∑ π, u.slice q X T U π * f X T U π

theorem slice_sym (X : z.X) (T U : TagSet z) :
    TwoSided T U (q.x ∘ X) (q.y ∘ X) (u.slice q X T U) :=
  u.sides X T U q.x q.y q.cen

def paths (z : Trial D) (f : Perm z.N → z.X → z.Paths → z.Paths → ℝ) :=
  ∑ π, ∑ X, ∑ w, ∑ v, z.sheet X w v π * f π X w v

theorem paths_mono {f g : Perm z.N → z.X → z.Paths → z.Paths → ℝ}
    (h : ∀ π X w v, X = z.S.start w → X = z.S.start v → f π X w v ≤ g π X w v) :
    paths z f ≤ paths z g := by
  refine sum_le_sum fun π _ => sum_le_sum fun X _ => sum_le_sum fun w _ =>
    sum_le_sum fun v _ => ?_
  by_cases hh : z.sheet X w v π = 0
  · rw [hh,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h π X w v (z.sheet_face hh).1 (z.sheet_face hh).2)
    (z.sheet_nn _ _ _ _)

theorem paths_add (f g : Perm z.N → z.X → z.Paths → z.Paths → ℝ) :
    paths z (fun π X w v => f π X w v + g π X w v) = paths z f + paths z g := by
  simp only [paths,mul_add,sum_add_distrib]

theorem paths_mul (f : Perm z.N → z.X → z.Paths → z.Paths → ℝ) (r : ℝ) :
    paths z (fun π X w v => f π X w v * r) = paths z f * r := by
  simp only [paths,sum_mul,mul_assoc]

theorem paths_marginal (f : Perm z.N → ℝ) :
    paths z (fun π _ _ _ => f π) = ∑ π, twisted z.totalWing π * f π := by
  simp only [paths,← sum_mul,z.sheet_total]

theorem paths_const (c : ℝ) : paths z (fun _ _ _ _ => c) = circle z.totalWing * c := by
  rw [paths_marginal (fun _ => c),← sum_mul,circle]

theorem mass_nn (z : Trial D) : 0 ≤ circle z.totalWing := by
  rw [← mul_one (circle _),← paths_const]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (z.sheet_nn _ _ _ _) zero_le_one

theorem sum_across {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [sum_comm (s:=(univ : Finset γ))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sum_exchange {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [sum_across (fun i j k => ∑ l, f i j k l)]
  exact sum_congr rfl fun _ _ => sum_across _

theorem draw_form (f : Score z) : u.draw q f =
    paths z (fun π X w v => (left u q w).avg fun T => (right u q v).avg fun U => f X T U π) := by
  rw [draw,paths,sum_comm (s:=(univ : Finset (Perm z.N)))]
  apply sum_congr rfl
  intro X _
  rw [sum_across]
  apply sum_congr rfl
  intro π _
  simp only [slice,jointMass,left,right,Law.avg,sum_mul,mul_sum]
  rw [sum_exchange]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem draw_marginal (f : Perm z.N → ℝ) :
    u.draw q (fun _ _ _ π => f π) = ∑ π, twisted z.totalWing π * f π := by
  rw [u.draw_form]
  simp only [Law.const,paths_marginal]

end Ready
end Brush

end Dilute
