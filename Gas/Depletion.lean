module

public import Gas.Pressure

/-!
# Depletion bound including a fixed number of distinguished particles
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}


variable {g β D C M E : ℝ} {n k : ℕ}

theorem Tuned.small_inv (b : Tuned D C M) : 1/M^2 ≤ 1/2 :=
  div_le_div_of_nonneg_left zero_le_one zero_lt_two (by nlinarith [b.d1,b.m4])

theorem Regime.upper_excess (a : Regime L N g β D) (b : Tuned D C M)
    (he : 0 ≤ E) {x : ℝ}
    (ht : (1-1/M^2)*x ≤ side L^2 * pot (extH N g (0 : Landscape L)) β + E) :
    x ≤ side L^2 * reference L N g (side L/M) + 4*((D+bulk D C)*N/M^2 + E) := by
  have hD := a.pos
  have hB := bulk_nn D C
  refine scaled_excess b.small_inv ?_ (by positivity) ht ?_
  · have h := mul_le_mul_of_nonneg_left (a.ref_bound (side L/M)) (show 0 ≤ 1/M^2 by positivity)
    have h' : 0 ≤ (D+2*bulk D C)*N/M^2 := by positivity
    simp only [div_eq_mul_inv _ (M^2)] at h h' ⊢
    linarith only [h,h',he]
  · have h := a.scaled_free b
    have h' : 0 ≤ D*N/M^2 := by positivity
    simp only [div_eq_mul_inv _ (M^2)] at h h' ⊢
    linarith only [h,h']

def coarse (D C : ℝ) := 4*(D+bulk D C)+12*C*reach D C^2
def offset (D M E : ℝ) (k : ℕ) := 4*E+D*k+D*(6*M^2)^3/2

variable {ι : Type} [Fintype ι] {v : ι → Config L n → ℝ} {Z : ℝ} {p : Law (Config L n)}

theorem Ensemble.remainder (av : Ensemble v Z p) (c : Local p C)
    (a : Regime L N g β D) (b : Tuned D C M) (hn : n+k=N) (he : 0 ≤ E)
    (ht : (1-1/M^2)*(side L^2 * form v Z (pathGen L n g)) ≤
      side L^2 * pot (extH N g (0 : Landscape L)) β + E) :
    side L^2 * chargeMean g (side L/M) v Z ≤ coarse D C * N / M^2 + offset D M E k := by
  have hl := av.scaled_lower c (a.fewer (show n ≤ N by omega)) b
  have hh := (a.upper_excess b he ht).trans (add_le_add_left (a.ref_split (side L/M) hn) _)
  have := b.c0
  have he' := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N by exact_mod_cast (show n ≤ N by omega))
    (show 0 ≤ C*reach D C^2/M^2 by positivity)
  unfold coarse offset
  simp only [div_eq_mul_inv _ (M^2)] at hl hh he' ⊢
  linarith only [hl,hh,he']


def dilution (D C : ℝ) := 3*(2*coarse D C+1+12*C*reach D C)

theorem Ensemble.condensation (av : Ensemble v Z p) (c : Local p C)
    (a : Regime L N g β D) (b : Tuned D C M) (hn : n+k=N) (he : 0 ≤ E)
    (ht : (1-1/M^2)*(side L^2 * form v Z (pathGen L n g)) ≤
      side L^2 * pot (extH N g (0 : Landscape L)) β + E) :
    depletion v Z ≤ dilution D C / M * N + 6*M*offset D M E k := by
  obtain ⟨hr,hu⟩ := b.range L
  have hS := side_pos L
  have hM := b.m0
  have hC := b.c0
  have ha := a.fewer (show n ≤ N by omega)
  have hd : 1/(M*side L) ≤ 1 := one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<1) (one_le_mul_of_one_le_of_one_le b.m1
        (by unfold side;linarith [Nat.cast_nonneg (α := ℝ) L])) |>.trans_eq (by norm_num)
  have hN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hc := size_nn L n a.repulsive hr.le hC
  refine (av.vacancies c a.repulsive hr.le hu (ha.small_size b le_rfl)
    (by positivity) hd).trans ?_
  have hj := av.remainder c a b hn he ht
  rw [show 2*chargeMean g (side L/M) v Z / (1/(M*side L)) =
    2*M/side L*(side L^2*chargeMean g (side L/M) v Z) by field_simp]
  calc
    _ ≤ 3*side L*(2*M/side L*(coarse D C * N / M^2 + offset D M E k) +
        N*(1/(M*side L)) + N*(12*C*(reach D C/(M*side L)))) := by
      have hm := ha.size_cap b le_rfl
      gcongr
    _ = _ := by unfold dilution; field_simp;ring

end Dilute
