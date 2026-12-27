module

public import Gas.TrialTail

/-!
# Marginalizing selected paths with pair repulsion
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

namespace Marks
variable {ι Ω : Type} [DecidableEq ι]
variable {S T I : Finset ι} {i j : ι}

def pair (c : Ω → Ω → ℝ) (S : Finset ι) (w : ι → Ω) :=
  (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else c (w i) (w j))/2

def weight (c : Ω → Ω → ℝ) (d : ι → Ω → ℝ) (S : Finset ι) (w : ι → Ω) :=
  (∏ i ∈ S, d i (w i)) * Real.exp (-pair c S w)

def addPath (c : Ω → Ω → ℝ) (d : ι → Ω → ℝ) (x : Ω) (j : ι) (y : Ω) :=
  d j y * Real.exp (-c y x)

variable {c : Ω → Ω → ℝ} {d e : ι → Ω → ℝ} {u v : ι → Ω}

theorem pair_split (hc : ∀ x y, c x y = c y x) (h : Disjoint S T) (w : ι → Ω) :
    pair c (S ∪ T) w = pair c S w + pair c T w + ∑ i ∈ S, ∑ j ∈ T, c (w i) (w j) := by
  have he (S T : Finset ι) (h : Disjoint S T) :
      (∑ i ∈ S, ∑ j ∈ T, if i = j then 0 else c (w i) (w j)) =
        ∑ i ∈ S, ∑ j ∈ T, c (w i) (w j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (show i ≠ j from fun h' => disjoint_left.mp h hi (h'.symm ▸ hj))]
  have hs : (∑ i ∈ T, ∑ j ∈ S, c (w i) (w j)) = ∑ i ∈ S, ∑ j ∈ T, c (w i) (w j) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hc _ _
  simp only [pair,sum_union h,sum_add_distrib,he _ _ h,he _ _ h.symm,hs]
  ring

theorem weight_congr (c : Ω → Ω → ℝ) (hd : ∀ i ∈ S, d i = e i) (hu : ∀ i ∈ S, u i = v i) :
    weight c d S u = weight c e S v := by
  unfold weight pair
  congr 1
  · exact prod_congr rfl fun i hi => by rw [hd i hi,hu i hi]
  congr 3
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hu i hi,hu j hj]

theorem weight_insert (hc : ∀ x y, c x y = c y x) (hi : i ∉ S)
    (d : ι → Ω → ℝ) (w : ι → Ω) :
    weight c d (insert i S) w = d i (w i) * weight c (addPath c d (w i)) S w := by
  have he := pair_split hc (show Disjoint S {i} by simp [hi]) w
  have hz : pair c {i} w = 0 := by simp [pair]
  rw [hz,union_singleton,add_zero] at he
  simp only [weight,he,prod_insert hi,sum_singleton,neg_add,Real.exp_add,addPath,
    prod_mul_distrib,← Real.exp_sum,← sum_neg_distrib]
  ring

variable [Fintype ι] [Fintype Ω]

def uniformSum (S : Finset ι) (f : (ι → Ω) → ℝ) :=
  (Fintype.card Ω:ℝ)^S.card / (Fintype.card (ι → Ω):ℝ) * ∑ w, f w

def partition (c : Ω → Ω → ℝ) (d : ι → Ω → ℝ) (S : Finset ι) :=
  uniformSum S (weight c d S)

theorem partition_congr (c : Ω → Ω → ℝ) (hd : ∀ i ∈ S, d i = e i) :
    partition c d S = partition c e S := by
  unfold partition
  congr 1
  exact funext fun _ => weight_congr c hd (fun _ _ => rfl)

theorem partition_empty [Nonempty Ω] (c : Ω → Ω → ℝ) (d : ι → Ω → ℝ) :
    partition c d ∅ = 1 := by
  simp [partition,uniformSum,weight,pair]

def slide (i : ι) (z : Ω × (ι → Ω)) := (z.2 i, Function.update z.2 i z.1)

omit [Fintype ι] [Fintype Ω] in
theorem slide_inv (i : ι) : Function.Involutive (slide (Ω:=Ω) i) := by
  intro z
  simp [slide]

theorem partition_insert (hc : ∀ x y, c x y = c y x) (hi : i ∉ S)
    (d : ι → Ω → ℝ) :
    partition c d (insert i S) = ∑ x, d i x * partition c (addPath c d x) S := by
  have he :
      (Fintype.card Ω:ℝ) * (∑ w, weight c d (insert i S) w) =
        ∑ x, ∑ w, d i x * weight c (addPath c d x) S w := by
    let f := fun z : Ω × (ι → Ω) => weight c d (insert i S) z.2
    let g := fun z : Ω × (ι → Ω) => d i z.1 * weight c (addPath c d z.1) S z.2
    have hu (z : Ω × (ι → Ω)) : f z = g (slide i z) := by
      unfold f g slide
      rw [weight_insert hc hi]
      exact congrArg (_ * ·) (weight_congr _ (fun _ _ => rfl) (fun j hj =>
        (Function.update_of_ne (show j ≠ i by exact fun he => hi (he ▸ hj)) _ _).symm))
    have h := Fintype.sum_equiv (slide_inv i).toPerm f g hu
    simp only [Fintype.sum_prod_type,f,g,sum_const,card_univ,nsmul_eq_mul] at h
    exact h
  simp only [partition,uniformSum,card_insert_of_notMem hi,pow_succ]
  have hh (x : Ω) : d i x * ((Fintype.card Ω:ℝ)^S.card / Fintype.card (ι → Ω) *
        ∑ w, weight c (addPath c d x) S w) =
      (Fintype.card Ω:ℝ)^S.card / Fintype.card (ι → Ω) *
        ∑ w, d i x * weight c (addPath c d x) S w := by rw [← mul_sum];ring
  simp_rw [hh]
  rw [← mul_sum,← he];ring

end Marks

end Dilute
