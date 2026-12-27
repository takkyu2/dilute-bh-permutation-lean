module

public import Gas.UniformPD
public import Gas.CountLimit

/-!
# Joint convergence of counts and masses for uniform permutations
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

open MeasureTheory
variable {f : Masses → ℝ} {C : ℝ}

theorem uniform_monomial (v : Counts k) :
    momentProduct (means none k) v = weight (bag v) := by
  change monomial none v = _
  simp only [monomial_factor,modeLimit,one_pow,prod_const_one,mul_one]

theorem UnitTest.uniform_joint (hf : UnitTest f C) (m : Counts k) :
    Tendsto (fun n => countMass n (fun M => f (fractions n M)) m)
      atTop (𝓝 (jointPoisson (means none k) m * PDmean f)) := by
  apply resolve_counts (n := id) (W := fun n M => f (fractions n M))
    (Eventually.of_forall fun n M _ => hf.lo _) (counts k) (means none k)
  intro v
  rw [uniform_monomial]
  refine ((hf.inserted_limit (bag_class v)).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop (bag v).sum] with n hn
  have h := extract (bag_class v) hn (fun U => f (fractions n U))
  simpa only [id,bag_selections,Nat.cast_prod,binomial] using h.symm

theorem uniform_counts (m : Counts k) :
    Tendsto (fun n => countMass n (fun _ => 1) m) atTop (𝓝 (jointPoisson (means none k) m)) := by
  have h : UnitTest (fun _ => 1) 0 := ⟨le_rfl,fun _ => zero_le_one,fun _ => le_rfl,by simp⟩
  simpa [PDmean] using h.uniform_joint m

theorem UnitTest.uniform_centered (hf : UnitTest f C) (m : Counts k) :
    Tendsto (fun n => countMass n (fun M => f (fractions n M) - PDmean f) m)
      atTop (𝓝 0) := by
  have h := (hf.uniform_joint m).sub ((uniform_counts m).mul_const (PDmean f))
  simp only [sub_self,countMass,mul_one] at h
  simp only [countMass,mul_sub,E_sub,mul_comm _ (PDmean f),E_scale]
  simpa only [mul_comm _ (PDmean f)] using h

end Dilute
