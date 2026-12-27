module

public import Gas.CommonFace

/-!
# Independent left and right invariance with both faces marked
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure TwoSided {V : Type} (T U : Finset (Fin N)) (x y : Fin N → V)
    (f : Perm N → ℝ) : Prop where
  nn : ∀ π, 0 ≤ f π
  symmetry : ∀ σ τ, Within σ T → Within τ U →
    (∀ i, x (σ i) = x i) → (∀ i, y (τ i) = y i) → ∀ π, f (σ * π * τ) = f π

variable {D : ℝ}
open Trial Marks
namespace Brush.Ready
variable {p : Brush D} {z : Trial D}
variable (a : p.Ready z) (c d : z.Point → z.Point) (X : z.X)
variable (T U : Finset (Fin z.N))

def jointMass (π : Perm z.N) :=
  ∑ w, ∑ v, z.sheet X w v π * (a.marks c w).pm T * (a.marks d v).pm U

theorem joint_nn (π : Perm z.N) : 0 ≤ a.jointMass c d X T U π :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (z.sheet_nn _ _ _ _)
    (Law.nn _ _)) (Law.nn _ _)

theorem marked_eq :
    z.S.measure z.N (fun w => (a.marks c w).pm T) X = a.marked c T X := by
  funext Y
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem joint_eq (π : Perm z.N) : a.jointMass c d X T U π =
    z.stitch (a.marked c T X) (a.marked d U X) π := by
  rw [jointMass,z.sheet_stitch X π (fun w => (a.marks c w).pm T)
    (fun v => (a.marks d v).pm U),a.marked_eq,a.marked_eq]

theorem joint_symm (σ τ : Perm z.N) (ht : Within σ T) (hu : Within τ U)
    (hc : ∀ i, c (X (σ i)) = c (X i)) (hd : ∀ i, d (X (τ i)) = d (X i)) (π) :
    a.jointMass c d X T U (σ * π * τ) = a.jointMass c d X T U π := by
  have he (i) : d (X (τ.symm i)) = d (X i) := by rw [← hd (τ.symm i),Equiv.apply_symm_apply]
  rw [a.joint_eq,a.joint_eq]
  symm
  refine Fintype.sum_equiv (rename τ) _ _ fun Z =>
    Fintype.sum_equiv (rename σ.symm) _ _ fun Y => ?_
  have hr : (Y ∘ σ.symm) ∘ (σ * π * τ) = (Y ∘ π) ∘ τ := by funext i;simp
  have hb : a.marked d U X (Z ∘ τ) = a.marked d U X Z := a.invariant d hu.back he Z
  rw [rename_apply,rename_apply,hr,z.U_labels τ,hb,a.invariant c ht hc]

theorem sides {V : Type} (x y : z.Point → V) (r : V → z.Point) :
    TwoSided T U (x ∘ X) (y ∘ X) (a.jointMass (r ∘ x) (r ∘ y) X T U) :=
  ⟨a.joint_nn _ _ _ _ _,fun σ τ ht hu hx hy => a.joint_symm _ _ X T U σ τ ht hu
    (fun i => congrArg r (hx i)) (fun i => congrArg r (hy i))⟩
end Brush.Ready

end Dilute
