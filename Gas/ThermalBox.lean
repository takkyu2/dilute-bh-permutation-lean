module

public import Gas.Box

/-!
# Factorization for the decoupled Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {k : ℕ} (e : Slots N k)

theorem box_unit {U : Raw L k} {V : Raw L (N-k)} (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    (box e U V)ᵀ * box e U V = 1 := by rw [box_transpose,box_mul,hu,hv,box_one]

theorem box_spectrum {A U : Raw L k} {B V : Raw L (N-k)} {E : Config L k → ℝ}
    {F : Config L (N-k) → ℝ} (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (ha : A = U * diagonal E * Uᵀ) (hb : B = V * diagonal F * Vᵀ) :
    box e A 1 + box e 1 B = box e U V * diagonal (fun X => E (tags e X) + F (rest e X))
      * (box e U V)ᵀ := by
  have hx : (fun X => E (tags e X) + F (rest e X)) =
      (fun X => E (tags e X)*1 + 1*F (rest e X)) := by ext; simp
  rw [hx,← diagonal_add (fun X => E (tags e X)*1) (fun X => 1*F (rest e X)),← box_diag e E (fun _ => 1),← box_diag e (fun _ => 1) F,
    diagonal_one,diagonal_one,mul_add,add_mul,box_transpose,box_mul,box_mul,box_mul,box_mul,
    Matrix.mul_one,Matrix.mul_one,mul_eq_one_comm.mp hu,mul_eq_one_comm.mp hv,ha,hb]

theorem box_thermal {A : Raw L k} {B : Raw L (N-k)} (ha : Aᵀ = A) (hb : Bᵀ = B) (β : ℝ) :
    thermal (box e A 1 + box e 1 B) β = box e (thermal A β) (thermal B β) := by
  obtain ⟨U,E,hu,heu⟩ := split_real ha
  obtain ⟨V,F,hv,hev⟩ := split_real hb
  rw [thermal_form (box_unit e hu hv) (box_spectrum e hu hv heu hev),
    thermal_form hu heu,thermal_form hv hev,box_transpose]
  have hw : (fun X => weight (E (tags e X) + F (rest e X)) β) =
      (fun X => weight (E (tags e X)) β * weight (F (rest e X)) β) := by
    funext X
    simp [weight,mul_add,Real.exp_add]
  rw [hw,← box_diag e (fun X => weight (E X) β) (fun Y => weight (F Y) β),box_mul,box_mul]

theorem thermal_scale {ι : Type} [Fintype ι] [DecidableEq ι] (A : SqR ι) (t s : ℝ) :
    thermal (s • A) t = thermal A (t*s) := by rw [thermal,thermal,smul_smul,neg_mul]

end Dilute
