module

public import Gas.TinyBox
public import Gas.Pay
public import Gas.Attenuate

/-!
# A label-swap ratio uniform in the size of the box for a bounded number of particles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N M n k : ℕ} {g β t G ε : ℝ}
namespace Winter

def fee (M : ℕ) (G : ℝ) := 0.02 + 2.02*G + 4.04*G*M

theorem swap_cap (a : Half L n t) (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M)
    (s : Switch N) (X Y : Config L N) :
    (micro L N g t ^ (n+n)) X Y ≤
      Real.exp (fee M G) * (micro L N g t ^ (n+n)) X (Y ∘ s.flip) := by
  let S := two L hg a.pos.le n
  have hb (i : Fin N) (w : Family (DoubleFilm L n) N) : bill S g t i w ≤ 2.02*G*M := by
    refine (sum_le_sum fun k _ => a.charge_cap hg (S.src (w i)) (S.dst (w i)) (w k)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) (Nat.cast_le.mpr hm)
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hg.trans hG))
  have he : S.measure N (bill S g t s.i + bill S g t s.j) X Y ≤ 4.04*G*M*S.matrix N X Y := by
    have hl := measure_mono S (f:=bill S g t s.i + bill S g t s.j)
      (h:=(4.04*G*M) • (fun _ => 1)) (fun w => by
        rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one]
        linarith only [hb s.i w,hb s.j w]) X Y
    rwa [map_smul,Segment.measure_base,Matrix.smul_apply,smul_eq_mul] at hl
  rw [← two_matrix L N hg a.pos.le n]
  have hh := (a.swap hg (fee M G) X Y s.ne).trans
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le) he)
  change S.matrix N X Y ≤ Real.exp (fee M G) * S.matrix N X (Y ∘ s.flip)
  change (1 + fee M G - 0.02 - 2.02*g) * S.matrix N X Y ≤
    Real.exp (fee M G) * S.matrix N X (Y ∘ s.flip) + 4.04*G*M*S.matrix N X Y at hh
  unfold fee at *
  linarith only [hh,mul_le_mul_of_nonneg_right hG (S.matrix_nn X Y)]

theorem half_kernel (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (hl : 16 ≤ side L)
    (s : Switch N) (X Y : Config L N) :
    paths L N g (side L^2) X Y ≤ Real.exp (fee M G) *
      paths L N g (side L^2) X (Y ∘ s.flip) := by
  have hs := side_pos L
  have he : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have h := mesh_limit (L:=L) (N:=N) hg (pow_pos hs 2)
  apply le_of_tendsto_of_tendsto ((h X Y).comp he) (((h X (Y ∘ s.flip)).comp he).const_mul _)
  filter_upwards [half_eventual hl] with n a
  have hc : side L^2 / ((n+n:ℕ):ℝ) = clock (side L^2/2) n := by
    rw [Nat.cast_add,← two_mul,clock,div_div]
  simp only [Function.comp_apply,mesh,hc]
  exact swap_cap a hg hG hm s X Y

def cost (M : ℕ) (G : ℝ) := max 1 (max (tiny M G) (Real.exp (fee M G)))

theorem ratio (hg : 0 ≤ g) (hG : g ≤ G) (hm : N ≤ M) (s : Switch N)
    (X Y : Config L N) :
    paths L N g (side L^2) X Y ≤ cost M G * paths L N g (side L^2) X (Y ∘ s.flip) := by
  have hh := (paths_sub (N:=N) (L:=L) hg (sq_nonneg (side L))).pos X (Y ∘ s.flip)
  rcases le_total (side L) 16 with hl|hl
  · exact (tiny_ratio hg hG hm hl X Y _).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hh)
  exact (half_kernel hg hG hm hl s X Y).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hh)

end Winter

end Dilute
