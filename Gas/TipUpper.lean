module

public import Gas.TipTest
public import Gas.Abundance

/-!
# Occupations on small sets and on fixed-radius balls
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

theorem sum_flag {ι : Type} (p : ι → Prop) [DecidablePred p] (s : Finset ι) :
    ∑ i ∈ s, flag (p i) = ((s.filter p).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [flag,h]

namespace Trial
variable (z : Trial D)

variable {A ε R : ℝ}

def zone (A : ℝ) (c : z.Point) := univ.filter fun y => separation c y ≤ A*z.h

theorem in_zone (A : ℝ) (c x : z.Point) : x ∈ z.zone A c ↔ separation c x ≤ A*z.h :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem zone_size (hA : 1 ≤ A) (c : z.Point) : ((z.zone A c).card:ℝ) ≤ 27*(A*z.h)^3 :=
  spatial_card c (one_le_mul_of_one_le_of_one_le hA (z.a.d1.trans z.a.h1))

def tipCount (b : Bool) (I : Finset z.Point) (w : z.Paths) :=
  univ.filter fun i => z.tip b (w i) ∈ I

theorem tipCount_card (b : Bool) (I : Finset z.Point) (w : z.Paths) :
    ((z.tipCount b I w).card:ℝ) = ∑ i, flag (z.tip b (w i) ∈ I) := by
  exact (sum_flag (fun i => z.tip b (w i) ∈ I) univ).symm

theorem tipCount_zone (b : Bool) (A : ℝ) (c : z.Point) (w : z.Paths) :
    z.tipCount b (z.zone A c) w = census (A*z.h) c (z.tips b w) := by
  rw [census,tipCount]
  exact filter_congr fun i _ => z.in_zone A c _

theorem Fine.free_tipCount {z : Trial D} (a : z.Fine) (c : z.Point) (b : Bool)
    {I : Finset z.Point} (hi : I ⊆ z.zone A c) :
    z.freeCost c (fun w => flag (z.tip b w ∈ I)) ≤
      I.card * (Real.exp (A/4)*walkCost) := by
  have he := a.free_tip c b I (A:=A) (fun x hx => (z.in_zone _ _ _).mp (hi hx)) zero_le_one
    (f:=fun _ _ => (1:ℝ)) (fun _ _ => by
      rw [one_mul];exact Real.one_le_exp (div_nonneg (sep_nn _ _) (mul_nonneg zero_le_two z.a.hp.le)))
  simpa only [mul_one,one_mul] using he

theorem sparse_set (hd : 0 < D) (A : ℝ) (hε : 0 < ε) :
    ∃ M > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ z in experiments D, ∀ (c : z.Point) b I, I ⊆ z.zone A c →
      (I.card : ℝ) ≤ M*z.h^3 →
      z.good r (fun w => ((z.tipCount b I w).card:ℝ) ≤ ε*z.loadB) := by
  obtain ⟨m,hm,r,hr,he⟩ := small_test hd hε
  let K := Real.exp (A/4)*walkCost
  have hk : 0 < K := mul_pos (Real.exp_pos _) walkCost_pos
  refine ⟨m/K,div_pos hm hk,r,hr,?_⟩
  filter_upwards [he,fine_mesh D] with z hz ha
  intro c b I hI hn
  simp only [tipCount_card]
  refine hz c (fun w => flag (z.tip b w ∈ I)) (fun _ => flag_nn _) (fun _ => flag_le _) ?_
  exact (ha.free_tipCount c b hI).trans ((mul_le_mul_of_nonneg_right hn hk.le).trans_eq
    (by field_simp))

theorem tip_upper (hd : 0 < D) (hA : 1 ≤ A) (b : Bool) :
    ∃ K > (0:ℝ), Typical (D:=D) (fun z w => ∀ c,
      ((census (A*z.h) c (z.tips b w)).card:ℝ) ≤ K*z.loadB) := by
  have hp := walkCost_pos
  have ha := zero_lt_one.trans_le hA
  obtain ⟨K,hK,r,hr,he⟩ := bounded_test hd zero_lt_one
    (show 0 < 27*A^3*(Real.exp (A/4)*walkCost) by positivity)
  refine ⟨K,hK,Typical.allSites hr ?_⟩
  filter_upwards [he,fine_mesh D] with z hz hf
  intro c
  simp only [← tipCount_zone,tipCount_card]
  refine hz c (fun w => flag (z.tip b w ∈ z.zone A c)) (fun _ => flag_nn _) (fun _ => flag_le _) ?_
  apply (hf.free_tipCount c b (I:=z.zone A c) (Subset.refl _)).trans
  exact (mul_le_mul_of_nonneg_right (z.zone_size hA c)
    (mul_nonneg (Real.exp_pos _).le hp.le)).trans_eq (by ring)

end Trial

end Dilute
