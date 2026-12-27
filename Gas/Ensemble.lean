module

public import Gas.Ground
public import Gas.Variational

/-!
# A ground state transform for ensembles with controlled position moments
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {ι : Type} [Fintype ι]

structure Ensemble (v : ι → Config L N → ℝ) (Z : ℝ) (p : Law (Config L N)) : Prop where
  pos : 0 < Z
  point : ∀ X, (∑ j, v j X ^ 2) / Z = p.pm X

def form {α : Type} [Fintype α] (v : ι → α → ℝ) (Z : ℝ) (A : SqR α) :=
  (∑ j, v j ⬝ᵥ A *ᵥ v j) / Z

def chargeMean (g r : ℝ) (v : ι → Config L N → ℝ) (Z : ℝ) :=
  (∑ j, remEnergy g r (v j)) / Z

variable {v : ι → Config L N → ℝ} {Z : ℝ} {p : Law (Config L N)} {g r C b : ℝ}

theorem Ensemble.sum (a : Ensemble v Z p) (F : Config L N → ℝ) :
    (∑ j, ∑ X, F X * (v j X)^2) / Z = p.avg F := by
  rw [sum_comm]
  simp only [← mul_sum, sum_div,mul_div_assoc,a.point,Law.avg]

theorem Ensemble.decompose (a : Ensemble v Z p) (hg : 0 ≤ g) (hu : r^2 ≤ side L^2) :
    form v Z (pathGen L N g) = p.avg (payment g r) + chargeMean g r v Z := by
  simp only [form,ground hg hu,sum_add_distrib,add_div,a.sum,chargeMean]

theorem Ensemble.lower (a : Ensemble v Z p) (c : Local p C)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hu : r^2 ≤ side L^2)
    (hs : size L N g r C ≤ 1/2) (h : ∀ x, walk L (r^2) x x ≤ b) :
    reference L N g r - coupling L g r / 2 * (N*b) - N * (12*C*size L N g r C ^ 2)
      + chargeMean g r v Z ≤ form v Z (pathGen L N g) := by
  have hl := p.mono (leading_low hg hu h (N := N))
  rw [p.const] at hl
  rw [a.decompose hg hu]
  linarith only [hl,(abs_le.mp (c.payment_error hg hr hu hs)).1]

theorem Ensemble.mass (a : Ensemble v Z p) :
    (∑ j, ∑ X, v j X ^ 2) / Z = 1 := by
  simpa only [one_mul,p.const] using a.sum (fun _ => 1)

theorem Ensemble.shift (a : Ensemble v Z p) (F : Config L N → ℝ) (D : Config L N) :
    (∑ j, ∑ X, F X * v j (X+D)^2) / Z = p.avg (fun X => F (X-D)) := by
  rw [← a.sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simpa only [add_sub_cancel_right] using sum_shift (fun X => F (X-D) * v j X ^ 2) D

end Dilute
