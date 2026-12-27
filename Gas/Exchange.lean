module

public import Gas.Bridge
public import Gas.Replace

/-!
# A pointwise exchange bound before the final trace
-/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology BH
open scoped ComplexConjugate

namespace Dilute

variable {L N : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {i j : Fin N}

def Bridge.change (b : Bridge S) (X Y : Config L N) (i j : Fin N) (w : Family Ω N) :=
  (b.free (X i) (Y j)).avg fun u => (b.free (X j) (Y i)).avg fun v =>
    pairSum S.cost (Function.update (Function.update w i u) j v)

theorem Bridge.cross (b : Bridge S) (X Y : Config L N) (ne : i ≠ j)
    (f : Family Ω N → ℝ) :
    (b.product X (Y ∘ Equiv.swap i j)).avg f = (b.product X Y).avg fun w =>
      (b.free (X i) (Y j)).avg fun u => (b.free (X j) (Y i)).avg fun v =>
        f (Function.update (Function.update w i u) j v) := by
  let p := fun k => b.free (X k) (Y k)
  let q := fun k => b.free (X k) (Y (Equiv.swap i j k))
  have h (k) (hi : k ≠ i) (hj : k ≠ j) : p k = q k := by
    simp [p,q,Equiv.swap_apply_of_ne_of_ne hi hj]
  simpa only [product,Function.comp_apply,p,q,Equiv.swap_apply_left,Equiv.swap_apply_right] using replace_two p q ne h f

theorem Bridge.exchange (b : Bridge S) (X Y : Config L N) (ne : i ≠ j)
    (f : Family Ω N → ℝ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hf : ∀ w, 0 ≤ f w)
    (h0 : bareWeight S X Y ≤ Real.exp d * bareWeight S X (Y ∘ Equiv.swap i j))
    (h1 : ∀ w, X = S.start w → Y = S.finish w →
      b.change X Y i j w ≤ pairSum S.cost w + (m + f w)) (r : ℝ) :
    (1 + r - d - m) * S.matrix N X Y ≤
      Real.exp r * min (S.matrix N X Y) (S.matrix N X (Y ∘ Equiv.swap i j)) + S.measure N f X Y := by
  rw [← sub_le_iff_le_add,mul_min_of_nonneg _ _ (Real.exp_pos r).le]
  apply le_min
  · have h : 0 ≤ S.measure N f X Y := by
      rw [Segment.measure_apply]
      exact sum_nonneg fun w _ => mul_nonneg (hf w) (S.fixed_nn _ _ _)
    exact (sub_le_self _ h).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp r]) (S.matrix_nn _ _))
  let p := b.product X Y
  let q := b.product X (Y ∘ Equiv.swap i j)
  let z := fun w : Family Ω N => Real.exp (-pairSum S.cost w)
  have h : (1+r-d-m) * p.avg z - p.avg (fun w => f w * z w) ≤ Real.exp (r-d) * q.avg z := by
    dsimp only [q]
    rw [b.cross X Y ne,← Law.smul,← Law.smul,← Law.sub]
    apply p.on_support
    intro w hw
    obtain ⟨hx,hy⟩ := b.endpoints hw
    rw [← sub_mul, show 1+r-d-m-f w = 1+(r-d)-(m+f w) by ring]
    exact tangent_two (b.free (X i) (Y j)) (b.free (X j) (Y i))
      (fun u v => pairSum S.cost (Function.update (Function.update w i u) j v))
        (h1 w hx hy)
  rw [b.matrix,b.matrix,b.measure]
  change (1+r-d-m) * (bareWeight S X Y * p.avg z) - bareWeight S X Y *
    p.avg (fun w => f w * z w) ≤ Real.exp r * (bareWeight S X (Y ∘ Equiv.swap i j) * q.avg z)
  rw [mul_left_comm,← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ => (b.pos _ _).le)).trans ?_
  have hq : 0 ≤ q.avg z := q.nonneg fun w => (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right h0 (mul_nonneg (Real.exp_pos _).le hq)).trans_eq ?_
  rw [Real.exp_sub]
  field_simp

end Dilute
