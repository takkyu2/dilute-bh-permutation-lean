module

public import Gas.Spatial

/-!
# Two offset partitions of a periodic line with a possibly incomplete final block
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ}

structure Ruler (L n : ℕ) where
  w : ℕ
  pos : 0 < w
  lower : (n+3)*(4*w) ≤ L+3
  upper : L+3 < (n+3+1)*(4*w)

namespace Ruler
variable (g : Ruler L n)

def start (x : CircleIndex n) : CircleIndex L := ↑(x.val * (4*g.w))

def label (b : ℕ) (u : CircleIndex L) : CircleIndex n :=
  ↑(min ((u.val + b*(2*g.w))/(4*g.w)) (n+2+b))

def seed (x y : CircleIndex n) : ℕ :=
  x.val*(4*g.w) + (if y = x then g.w else 3*g.w)

theorem radius_near (k : ℕ) (u : CircleIndex L) (a : ℕ) (h1 : u.val ≤ k + a) (h2 : k ≤ u.val + a) :
    radius ((k:CircleIndex L) - u) ≤ a := by
  have he := radius_int L ((k:ℤ) - (u.val:ℤ))
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  exact he.trans (by omega)

theorem near_start (b : ℕ) (hb : b ≤ 1) (u : CircleIndex L) :
    radius (g.start (g.label b u) - u) ≤ 8*g.w := by
  let t := u.val+b*(2*g.w)
  let k := min (t/(4*g.w)) (n+2+b)
  have hw := g.pos
  have hu := u.val_lt
  have hk : k ≤ n+2+b := min_le_right _ _
  have hs : k*(4*g.w) ≤ t := (Nat.le_div_iff_mul_le (by omega)).mp (min_le_left _ _)
  have hm : t ≤ u.val+2*g.w :=
    Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (2*g.w) hb) _
  have h0 : u.val ≤ t := Nat.le_add_right _ _
  have he : n+3 ≤ k+1 ∨ k = t/(4*g.w) := by
    unfold k
    omega
  have hl : u.val ≤ k*(4*g.w)+8*g.w := by
    rcases he with h|h
    · have hh := (g.upper.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)))
      change L+3 < (k+1+1)*(4*g.w) at hh
      rw [Nat.add_mul (k+1),Nat.add_mul k,one_mul] at hh
      omega
    have hh := Nat.lt_mul_div_succ t (show 0 < 4*g.w by omega)
    rw [mul_comm,← h,Nat.add_mul,one_mul] at hh
    omega
  change radius (g.start (k:CircleIndex n) - u) ≤ _
  by_cases h : k < n+3
  · rw [start,ZMod.val_natCast_of_lt h]
    exact radius_near _ _ _ hl (by omega)
  have hk' : k = n+3 := by omega
  rw [hk',ZMod.natCast_self,start,ZMod.val_zero,zero_mul,Nat.cast_zero]
  have hh := g.upper
  rw [Nat.add_mul (n+3),one_mul] at hh
  rw [hk'] at hs
  have hp := radius_near (L+3) u (8*g.w) (by omega) (by omega)
  rwa [ZMod.natCast_self] at hp

theorem no_wrap {k r : ℕ} (hl : r ≤ k) (hu : k + r ≤ L+3)
    (u : CircleIndex L) (h : radius ((k:CircleIndex L)-u) < r) :
    k < u.val + r ∧ u.val < k + r := by
  let t := ((k:CircleIndex L)-u).valMinAbs
  have ht : t.natAbs < r := h
  let v := ((k:ℤ)-t).toNat
  have hv : (v:ℤ) = (k:ℤ)-t := by unfold v;omega
  have he : (v:CircleIndex L) = u := by
    have hh := congrArg (fun z : ℤ => (z:CircleIndex L)) hv
    simp only [Int.cast_natCast,Int.cast_sub,t,ZMod.coe_valMinAbs,sub_sub_cancel] at hh
    exact hh
  have hv' : u.val = v := by
    rw [← he,ZMod.val_natCast_of_lt (by omega : v < L+3)]
  omega

theorem shared (x y : CircleIndex n) (hy : y = x ∨ y = x+1)
    (u : CircleIndex L) (h : radius ((g.seed x y:CircleIndex L)-u) < g.w) :
    g.label 0 u = x ∧ g.label 1 u = y := by
  have hw := g.pos
  have hx := x.val_lt
  have ht := (Nat.mul_le_mul_right (4*g.w) (show x.val+1 ≤ n+3 from hx)).trans g.lower
  rw [Nat.add_mul,one_mul] at ht
  have hl := no_wrap (r:=g.w) (k:=g.seed x y) (by unfold seed;split <;> omega)
    (by unfold seed;split <;> omega) u h
  unfold seed at hl
  have h0 : (u.val + 0*(2*g.w))/(4*g.w) = x.val := by
    split at hl <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul,zero_mul] <;> omega
  rw [label,label,h0,min_eq_left (by omega),ZMod.natCast_zmod_val]
  refine ⟨rfl,?_⟩
  split at hl
  next h =>
    have h1 : (u.val + 1*(2*g.w))/(4*g.w) = x.val := by
      apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul] <;> omega
    rw [h1,min_eq_left (by omega),ZMod.natCast_zmod_val,h]
  next h =>
    have h1 : (u.val + 1*(2*g.w))/(4*g.w) = x.val+1 := by
      apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul] <;> omega
    rw [h1,min_eq_left (by omega),Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,hy.resolve_left h]

end Ruler

end Dilute
