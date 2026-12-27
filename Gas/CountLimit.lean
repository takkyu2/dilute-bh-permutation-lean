module

public import Gas.Joint

/-!
# The Poisson product is normalized and every individual probability converges
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {μ : Fin k → ℝ} {D : ℝ} {r : Run} {b : Option ℝ}

def means (b : Option ℝ) (k : ℕ) : Fin k → ℝ := fun i => intensityAt b (lengthOf i)

def countMass (N : ℕ) (F : Shape → ℝ) (m : Counts k) :=
  E N (fun M => point m (counts k M) * F M)

theorem joint_nn (h : ∀ i, 0 ≤ μ i) (m : Counts k) : 0 ≤ jointPoisson μ m :=
  prod_nonneg fun i _ => poisson_nn (h i) _

theorem joint_sum (h : ∀ i, 0 ≤ μ i) : HasSum (jointPoisson μ) 1 := by
  induction k with
  | zero =>
    have he := hasSum_unique (jointPoisson μ)
    simpa [jointPoisson] using he
  | succ k ih =>
    let ν (i : Fin k) := μ i.succ
    have hv : ∀ i, 0 ≤ ν i := fun i => h i.succ
    have hu := poisson_sum (μ 0)
    have hw := ih hv
    have hs := hu.summable.mul_of_nonneg hw.summable (poisson_nn (h 0)) (joint_nn hv)
    have he := tsum_mul_tsum_of_summable_norm hu.summable.norm hw.summable.norm
    rw [hu.tsum_eq,hw.tsum_eq,one_mul] at he
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff,he]
    refine hs.hasSum.congr_fun fun x => ?_
    rw [Function.comp_apply,jointPoisson,Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ];rfl

theorem AsRatio.nn (h : AsRatio r b) (k : ℕ) : ∀ i, 0 ≤ means b k i :=
  fun i => (h.positive _ (length_pos i)).le

theorem Dilution.count_limit (a : Dilution r D) (h : AsRatio r b) (m : Counts k) :
    Tendsto (fun n => countMass (r.N n) (r.F n) m)
      atTop (𝓝 (jointPoisson (means b k) m)) := by
  have hw : EventuallyNonneg r.N r.F := a.nn.mono fun _ hn M _ => hn M
  have he := resolve_counts hw (counts k) (means b k) (c := 1)
    (fun v => by rw [mul_one];exact a.moments h v) m
  rwa [mul_one] at he

theorem countMass_point (N : ℕ) (F : Shape → ℝ) (m : Counts k) :
    countMass N F m = E N (fun M => if counts k M = m then F M else 0) := by
  simp only [countMass,point_eq,ite_mul,one_mul,zero_mul]

theorem countMass_sum (N : ℕ) (F : Shape → ℝ) (S : Finset (Counts k)) (f : Counts k → ℝ) :
    (∑ m ∈ S, f m * countMass N F m) =
      E N (fun M => if counts k M ∈ S then f (counts k M) * F M else 0) := by
  simp only [countMass_point,← E_scale,← E_sum,mul_ite,mul_zero,sum_ite_eq]

theorem countMass_total (N : ℕ) (F : Shape → ℝ) (S : Finset (Counts k)) :
    ∑ m ∈ S, countMass N F m = E N (fun M => if counts k M ∈ S then F M else 0) := by
  simpa only [one_mul] using countMass_sum N F S (fun _ => 1)

end Dilute
