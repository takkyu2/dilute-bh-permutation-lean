module

public import Gas.Bridge
public import Gas.Replace

/-!
# A switch of two names and its exact decomposition of the contact energy
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Switch (N : ℕ) where
  i : Fin N
  j : Fin N
  ne : i ≠ j

namespace Switch
variable {Ω : Type} (s : Switch N)

def flip := Equiv.swap s.i s.j
def out := (univ.erase s.i).erase s.j

theorem outside {k : Fin N} : k ∈ s.out ↔ k ≠ s.i ∧ k ≠ s.j := by
  simp [out,and_comm]

@[simp] theorem first : s.flip s.i = s.j := Equiv.swap_apply_left _ _
@[simp] theorem second : s.flip s.j = s.i := Equiv.swap_apply_right _ _
@[simp] theorem involutive (x : Fin N) : s.flip (s.flip x) = x := Equiv.swap_apply_self _ _ _
@[simp] theorem twice : s.flip * s.flip = 1 := by ext; simp
@[simp] theorem inv : s.flip⁻¹ = s.flip := by simp [flip]
theorem fixed {k : Fin N} (h : k ∈ s.out) : s.flip k = k :=
  Equiv.swap_apply_of_ne_of_ne (s.outside.mp h).1 (s.outside.mp h).2

theorem split_sum (f : Fin N → ℝ) :
    ∑ k, f k = f s.i + f s.j + ∑ k ∈ s.out, f k := by
  rw [add_assoc,out,add_sum_erase _ _ (mem_erase.mpr ⟨s.ne.symm,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem split_prod (f : Fin N → ℝ) :
    ∏ k, f k = f s.i * f s.j * ∏ k ∈ s.out, f k := by
  rw [mul_assoc,out,mul_prod_erase _ _ (mem_erase.mpr ⟨s.ne.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ _)]

def set (w : Family Ω N) (u v : Ω) := Function.update (Function.update w s.i u) s.j v

@[simp] theorem set_first (w : Family Ω N) (u v : Ω) : s.set w u v s.i = u := by simp [set,s.ne]
@[simp] theorem set_second (w : Family Ω N) (u v : Ω) : s.set w u v s.j = v := by simp [set]
theorem set_out (w : Family Ω N) (u v : Ω) {k : Fin N} (h : k ∈ s.out) : s.set w u v k = w k := by
  simp [set,(s.outside.mp h).1,(s.outside.mp h).2]

def avoids (q : Switch N) := q.i ∈ s.out ∧ q.j ∈ s.out

theorem avoids.symm {p q : Switch N} (h : p.avoids q) : q.avoids p := by
  simp only [avoids,outside] at *
  exact ⟨⟨h.1.1.symm,h.2.1.symm⟩,h.1.2.symm,h.2.2.symm⟩

def fee (c : Ω → Ω → ℝ) (I : Finset (Fin N)) (w : Family Ω N) (u v : Ω) :=
  c u v + ∑ k ∈ s.out ∩ I, (c u (w k) + c v (w k))

def bathFee (c : Ω → Ω → ℝ) (w : Family Ω N) :=
  (∑ k ∈ s.out, ∑ l ∈ s.out, if k = l then 0 else c (w k) (w l))/2

theorem energy (c : Ω → Ω → ℝ) (sym : ∀ u v, c u v = c v u) (w : Family Ω N) (u v : Ω) :
    pairSum c (s.set w u v) = s.fee c univ w u v + s.bathFee c w := by
  unfold pairSum fee bathFee
  rw [s.split_sum,s.split_sum,s.split_sum,inter_univ]
  simp only [set_first,set_second,s.ne,Ne.symm s.ne,ite_true,ite_false]
  have hi (k : Fin N) (hk : k ∈ s.out) := s.outside.mp hk
  have H (k : Fin N) (hk : k ∈ s.out) :
      (∑ l, if k = l then 0 else c (s.set w u v k) (s.set w u v l)) =
        c u (w k) + c v (w k) + ∑ l ∈ s.out, if k = l then 0 else c (w k) (w l) := by
    rw [s.split_sum,ite_eq_right (hi k hk).1,ite_eq_right (hi k hk).2,
      s.set_out w u v hk,s.set_first,s.set_second,sym u,sym v]
    exact congrArg (_ + ·) (sum_congr rfl fun l hl => by rw [s.set_out w u v hl])
  rw [sum_congr (s₁ := s.out) rfl H]
  have h1 : (∑ l ∈ s.out, if s.i = l then 0 else c u (s.set w u v l)) =
      ∑ l ∈ s.out, c u (w l) := sum_congr rfl fun l hl => by
    rw [ite_eq_right (hi l hl).1.symm,s.set_out w u v hl]
  have h2 : (∑ l ∈ s.out, if s.j = l then 0 else c v (s.set w u v l)) =
      ∑ l ∈ s.out, c v (w l) := sum_congr rfl fun l hl => by
    rw [ite_eq_right (hi l hl).2.symm,s.set_out w u v hl]
  rw [h1,h2,sym v u]
  simp only [sum_add_distrib]
  ring

end Switch

end Dilute
