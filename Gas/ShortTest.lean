module

public import Gas.CountLimit

/-!
# Uniform short-profile comparison by finite truncation on a countable space
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {F P : Shape → ℝ} {S : Finset (Counts k)} {q : Counts k → ℝ}
    {ε : ℝ} {D : ℝ} {r : Run} {b : Option ℝ}

def costShort (N : ℕ) (F : Shape → ℝ) (S : Finset (Counts k)) (q : Counts k → ℝ) :=
  (E N F - ∑ m ∈ S, countMass N F m) + ∑ m ∈ S, |countMass N F m - q m|

theorem costShort_bound (hF : ∀ M, 0 ≤ F M) (S : Finset (Counts k)) (q : Counts k → ℝ)
    (f : Shape → ℝ) (hf : ∀ M, |f M| ≤ 1) :
    |E N (fun M => f (short k M)*F M) - ∑ m ∈ S, f (bag m)*q m| ≤ costShort N F S q := by
  let v := ∑ m ∈ S, f (bag m)*countMass N F m
  refine (abs_sub_le _ v _).trans (add_le_add ?_ ?_)
  · unfold v
    rw [countMass_sum,countMass_total,← E_sub,← E_sub]
    refine (E_abs _ _).trans (E_mono ?_)
    intro M hm
    rw [bag_counts (mem_classes.mp hm).1]
    split_ifs
    · simp
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (hF _)]
    exact mul_le_of_le_one_left (hF _) (hf _)
  unfold v
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro m _
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf _)

theorem costShort_compare (hF : ∀ M, 0 ≤ F M) (hP : ∀ M, 0 ≤ P M)
    (h : costShort N F S q + costShort N P S q ≤ ε) : ShortBound N k F P ε := by
  intro f hf
  simp only [mul_sub,E_sub]
  refine (le_abs_self _).trans ((abs_sub_le _ (∑ m ∈ S, f (bag m)*q m) _).trans ?_)
  rw [abs_sub_comm (∑ m ∈ S, f (bag m)*q m)]
  exact (add_le_add (costShort_bound hF S q f hf) (costShort_bound hP S q f hf)).trans h

theorem costShort_limit {n : ℕ → ℕ} {W : ℕ → Shape → ℝ} (h : ∀ᶠ i in atTop, E (n i) (W i) = 1)
    (hp : ∀ m : Counts k, Tendsto (fun i => countMass (n i) (W i) m) atTop (𝓝 (q m)))
    (S : Finset (Counts k)) :
    Tendsto (fun i => costShort (n i) (W i) S q) atTop (𝓝 (1-∑ m ∈ S, q m)) := by
  have he : Tendsto (fun i => E (n i) (W i)) atTop (𝓝 1) := tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm)
  have hh := tendsto_finsetSum S fun m _ => ((hp m).sub_const (q m)).abs
  simpa only [sub_self,abs_zero,sum_const_zero,add_zero,costShort] using
    (he.sub (tendsto_finsetSum S fun m _ => hp m)).add hh

theorem Dilution.short_bound (a : Dilution r D) (hr : AsRatio r b) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ShortBound (r.N i) k (r.F i) (r.free.F i) ε := by
  let q := jointPoisson (means b k)
  have ht : Tendsto (fun S : Finset (Counts k) => ∑ m ∈ S, q m) atTop (𝓝 1) :=
    joint_sum (hr.nn k)
  obtain ⟨S,hS⟩ := (ht.eventually (eventually_gt_nhds
    (show 1-ε/2 < 1 by linarith))).exists
  have h' : AsRatio r.free b := by cases b <;> exact hr
  have h := costShort_limit a.norm (a.count_limit hr) S
  have hu := costShort_limit a.ideal.norm (a.ideal.count_limit h') S
  have hl : (1-∑ m ∈ S, q m)+(1-∑ m ∈ S, q m) < ε := by linarith
  filter_upwards [a.nn,a.ideal.nn,(h.add hu).eventually (eventually_lt_nhds hl)] with i hf hp hh
  exact costShort_compare hf hp hh.le

end Dilute
