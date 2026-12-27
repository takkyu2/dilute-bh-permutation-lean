module

public import Gas.CloudCost

/-!
# Simultaneously excluding high-price and overcrowded endpoints
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A K J M ε : ℝ}

def calm (K J M : ℝ) (w : z.Paths) (b : Bool) (x : z.Point) :=
  ¬crowded (z.tips b w) (z.spacing K) J x ∧ z.externalPrice b x w univ ≤ M

def unfit (A K J M : ℝ) (w : z.Paths) (b : Bool) (c : z.Point) :=
  (census (A*z.h) c (z.tips b w)).filter fun j => ¬z.calm K J M w b (z.tips b w j)

def expensive (A K J M : ℝ) (w : z.Paths) (b : Bool) (c : z.Point) :=
  (census (A*z.h) c (z.tips b w)).filter fun j =>
    ¬crowded (z.tips b w) (z.spacing K) J (z.tips b w j) ∧
      M < z.externalPrice b (z.tips b w j) w univ

def quiet (A K J M ε : ℝ) (w : z.Paths) :=
  ∀ b c, ((z.unfit A K J M w b c).card:ℝ) ≤ ε*z.loadB

theorem Fine.expensive_bound {z : Trial D} (a : z.Fine) (hk : 2 ≤ K)
    (hl : z.spacing K ≤ z.h) (hj : 0 ≤ J)
    (A M : ℝ) (w : z.Paths) (b : Bool) (c : z.Point) :
    ((z.expensive A K J M w b c).card:ℝ) * M ≤ cloudFactor A J * ∑ i, z.localTime c (w i) := by
  let I := z.expensive A K J M w b c
  have hs : Sparse I (z.tips b w) (z.spacing K) J :=
    z.not_crowded_sparse _ fun j hj => (mem_filter.mp hj).2.1
  have hc (j) (hj : j ∈ I) : separation c (z.tips b w j) ≤ A*z.h :=
    (mem_filter.mp (mem_filter.mp hj).1).2
  apply le_trans _ (a.cloud_all hk hl hj hs hc b w)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => (mem_filter.mp hj).2.2.le

theorem unfit_le (A K J M : ℝ) (w : z.Paths) (b : Bool) (c : z.Point) :
    ((z.unfit A K J M w b c).card:ℝ) ≤ ((z.excess (z.tips b w) K J A c).card:ℝ) +
      ((z.expensive A K J M w b c).card:ℝ) := by
  rw [← Nat.cast_add,Nat.cast_le]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  rw [mem_union]
  simp only [excess,expensive,mem_filter]
  obtain ⟨hx,he⟩ := mem_filter.mp hi
  unfold calm at he
  by_cases hc : crowded (z.tips b w) (z.spacing K) J (z.tips b w i)
  · exact Or.inl ⟨hx,hc⟩
  exact Or.inr ⟨hx,hc,lt_of_not_ge fun h => he ⟨hc,h⟩⟩

theorem quiet_bound (hd : 0 < D) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ K ≥ (2:ℝ), ∃ J > (0:ℝ), ∃ M > (0:ℝ),
      Typical (D:=D) (fun z => z.quiet A K J M ε) := by
  obtain ⟨K,hK,J,hJ,h1⟩ := decongest hd hA (half_pos hε)
  obtain ⟨C,hC,h2⟩ := time_bound hd
  let M := cloudFactor A J * C / (ε/2)
  have hp : 0 < cloudFactor A J := by unfold cloudFactor;positivity
  have hm : 0 < M := by unfold M;positivity
  refine ⟨K,hK,J,hJ,M,hm,(h1.and h2).imp ?_⟩
  filter_upwards [fine_mesh D,spacing_cap hK (D:=D)] with z hz hl
  intro w hw b c
  have he := (hz.expensive_bound hK hl hJ.le A M w b c).trans
    (mul_le_mul_of_nonneg_left (hw.2 c) hp.le)
  have hh : ((z.expensive A K J M w b c).card:ℝ) ≤ ε/2*z.loadB := by
    apply le_of_mul_le_mul_right _ hm
    exact he.trans_eq (by unfold M;field_simp)
  exact (z.unfit_le A K J M w b c).trans ((add_le_add (hw.1 b c) hh).trans_eq (by ring))

end Trial

end Dilute
