module

public import Mathlib

/-!
# Finite sampling laws and independent replacements
-/

@[expose] public section
noncomputable section

/-!
## Finite product probability and resampling at a specified set of indices
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

structure Law (Ω : Type) [Fintype Ω] where
  pm : Ω → ℝ
  nn : ∀ a, 0 ≤ pm a
  mass : ∑ a, pm a = 1

namespace Law

variable {Ω T : Type} [Fintype Ω] [Fintype T] (p : Law Ω)

def avg (f : Ω → ℝ) := ∑ a, f a * p.pm a

theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← mul_sum,p.mass,mul_one]

theorem add (f k : Ω → ℝ) :
    p.avg (fun a => f a + k a) = p.avg f + p.avg k := by
  simp only [avg,add_mul,sum_add_distrib]

theorem sub (f k : Ω → ℝ) :
    p.avg (fun a => f a - k a) = p.avg f - p.avg k := by
  simp only [avg,sub_mul,sum_sub_distrib]

theorem smul (c : ℝ) (f : Ω → ℝ) :
    p.avg (fun a => c * f a) = c * p.avg f := by
  simp only [avg,mul_assoc,← mul_sum]

theorem mul (f : Ω → ℝ) (c : ℝ) :
    p.avg (fun a => f a * c) = p.avg f * c := by
  simp only [avg,mul_right_comm _ c,← sum_mul]

theorem sum {ι : Type} (I : Finset ι) (f : ι → Ω → ℝ) :
    p.avg (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, p.avg (f i) := by
  simp only [avg,sum_mul]
  rw [sum_comm]

theorem swap (q : Law T) (f : Ω → T → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  simp only [avg,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable {p} {f k : Ω → ℝ}

theorem mono (p : Law Ω) (h : ∀ a, f a ≤ k a) : p.avg f ≤ p.avg k :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (p.nn a)

theorem on_support (p : Law Ω) (h : ∀ a, 0 < p.pm a → f a ≤ k a) : p.avg f ≤ p.avg k := by
  apply sum_le_sum
  intro a _
  rcases (p.nn a).eq_or_lt with ha|ha
  · simp [← ha]
  exact mul_le_mul_of_nonneg_right (h a ha) ha.le

theorem congr (p : Law Ω) (h : ∀ a, 0 < p.pm a → f a = k a) : p.avg f = p.avg k :=
  le_antisymm (p.on_support fun a ha => (h a ha).le)
    (p.on_support fun a ha => (h a ha).ge)

theorem nonneg (p : Law Ω) (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.avg f :=
  sum_nonneg fun a _ => mul_nonneg (hf a) (p.nn a)

theorem witness (p : Law Ω) : ∃ a, 0 < p.pm a := by
  by_contra! h
  exact (by linarith only [p.mass,sum_nonpos (s := univ) fun a _ => h a] : False)

theorem pos (p : Law Ω) (hf : ∀ a, 0 < f a) : 0 < p.avg f := by
  obtain ⟨a,ha⟩ := p.witness
  exact lt_of_lt_of_le (mul_pos (hf a) ha)
    (single_le_sum (f := fun i => f i * p.pm i)
      (fun i _ => mul_nonneg (hf i).le (p.nn i)) (mem_univ a))

theorem jensen (p : Law Ω) (f : Ω → ℝ) :
    Real.exp (p.avg f) ≤ p.avg (fun a => Real.exp (f a)) := by
  have he := p.mono fun a => Real.add_one_le_exp (f a-p.avg f)
  simp only [p.add,p.sub,p.const,sub_self,zero_add,Real.exp_sub,div_eq_mul_inv,p.mul] at he
  rw [← div_eq_mul_inv,one_le_div (Real.exp_pos _)] at he
  exact he

end Law

end

section

namespace Law

variable {Ω T : Type} [Fintype Ω] [Fintype T]

def unit (x : Ω) : Law Ω where
  pm a := if x = a then 1 else 0
  nn _ := by split <;> simp
  mass := by simp

theorem unit_avg (x : Ω) (f : Ω → ℝ) : (unit x).avg f = f x := by
  simp [unit,avg,mul_ite]

def mix (p : Law Ω) (q : Ω → Law T) : Law T where
  pm i := p.avg fun a => (q a).pm i
  nn i := p.nonneg fun a => (q a).nn i
  mass := by rw [← p.sum univ (fun i a => (q a).pm i)];simp only [mass,p.const]

theorem mix_avg (p : Law Ω) (q : Ω → Law T) (f : T → ℝ) :
    (p.mix q).avg f = p.avg (fun a => (q a).avg f) := by
  simp only [avg,mix,mul_sum,sum_mul]
  rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

def tilt (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) : Law Ω where
  pm a := f a*p.pm a / p.avg f
  nn a := div_nonneg (mul_nonneg (hf a).le (p.nn a)) (p.pos hf).le
  mass := by rw [← sum_div]; exact div_self (p.pos hf).ne'

theorem tilt_avg (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) (k : Ω → ℝ) :
    (p.tilt f hf).avg k = p.avg (fun a => f a*k a) / p.avg f := by
  simp only [tilt,avg,← mul_div_assoc,← sum_div,mul_assoc,mul_left_comm (k _)]

theorem jensen_fee (p : Law Ω) (f : Ω → ℝ) (hf : ∀ a, 0 < f a) (k : Ω → ℝ) {c : ℝ}
    (hc : p.avg (fun a => f a*k a) ≤ p.avg f*c) :
    p.avg f ≤ Real.exp c * p.avg (fun a => f a*Real.exp (-k a)) := by
  have hx := (p.tilt f hf).jensen (fun a => -k a)
  have hn (a : Law Ω) : a.avg (fun i => -k i) = -a.avg k := by simp [avg]
  rw [hn,tilt_avg,tilt_avg,Real.exp_neg,← one_div] at hx
  have he : Real.exp (p.avg (fun a => f a*k a) / p.avg f) ≤ Real.exp c :=
    Real.exp_le_exp.mpr ((div_le_iff₀' (p.pos hf)).mpr hc)
  have ht := (one_div_le_one_div_of_le (Real.exp_pos _) he).trans hx
  rw [div_le_div_iff₀ (Real.exp_pos _) (p.pos hf),one_mul,mul_comm _ (Real.exp c)] at ht
  exact ht

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype T]

def Knows (I : Finset κ) {X : Type} (f : (κ → Ω) → X) : Prop :=
  ∀ A B, (∀ i ∈ I, A i = B i) → f A = f B

def patch (I : Finset κ) (A B : κ → Ω) := fun i => if i ∈ I then A i else B i

omit [Fintype κ] [Fintype Ω] in
theorem patch_yes {i : κ} {I : Finset κ} (hi : i ∈ I) (A B : κ → Ω) :
    patch I A B i = A i := ite_eq_left hi

omit [Fintype κ] [Fintype Ω] in
theorem patch_no {i : κ} {I : Finset κ} (hi : i ∉ I) (A B : κ → Ω) :
    patch I A B i = B i := ite_eq_right hi

omit [Fintype κ] [Fintype Ω] in
theorem Knows.patch_eq {I : Finset κ} {X : Type} {f : (κ → Ω) → X} (hf : Knows I f)
    (A B : κ → Ω) : f (patch I A B) = f A :=
  hf _ _ fun _ hi => patch_yes hi _ _

omit [Fintype κ] [Fintype Ω] [DecidableEq κ] in
theorem Knows.extends_to {I J : Finset κ} {X : Type} {f : (κ → Ω) → X} (hf : Knows I f)
    (h : I ⊆ J) : Knows J f :=
  fun A B hab => hf A B fun i hi => hab i (h hi)

namespace Law

def pi (p : κ → Law Ω) : Law (κ → Ω) where
  pm A := ∏ i, (p i).pm (A i)
  nn _ := prod_nonneg fun _ _ => nn _ _
  mass := by rw [← Fintype.prod_sum (fun i a => (p i).pm a)];simp only [mass,prod_const_one]

theorem pi_prod (p : κ → Law Ω) (f : κ → Ω → ℝ) :
    (pi p).avg (fun A => ∏ i, f i (A i)) = ∏ i, (p i).avg (f i) := by
  simp only [pi,avg,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => f i a * (p i).pm a)).symm

theorem pi_one (p : κ → Law Ω) (i : κ) (f : Ω → ℝ) :
    (pi p).avg (fun A => f (A i)) = (p i).avg f := by
  let v := fun j a => if j=i then f a else 1
  have hr (A : κ → Ω) : f (A i) = ∏ j, v j (A j) := by simp [v]
  have ht (j) : (p j).avg (v j) = if j=i then (p i).avg f else 1 := by
    by_cases h : j=i <;> simp [v,h,const]
  simp_rw [hr,pi_prod,ht]
  simp

theorem pi_subprod (p : κ → Law Ω) (I : Finset κ) (f : κ → Ω → ℝ) :
    (pi p).avg (fun A => ∏ i ∈ I, f i (A i)) = ∏ i ∈ I, (p i).avg (f i) := by
  let v := fun i a => if i ∈ I then f i a else 1
  have ht (i) : (p i).avg (v i) = if i ∈ I then (p i).avg (f i) else 1 := by
    by_cases h : i ∈ I <;> simp [v,h,const]
  simpa only [ht,v,← prod_filter,filter_mem_eq_inter,univ_inter] using pi_prod p v

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype T]

omit [Fintype κ] [Fintype Ω] in
def splice (I : Finset κ) : Equiv.Perm ((κ → Ω) × (κ → Ω)) where
  toFun u := (patch I u.1 u.2,patch I u.2 u.1)
  invFun u := (patch I u.1 u.2,patch I u.2 u.1)
  left_inv u := by
    ext <;> simp only [patch] <;> split <;> rfl
  right_inv u := by
    ext <;> simp only [patch] <;> split <;> rfl

namespace Law

theorem shuffle (I : Finset κ) (p q : κ → Law Ω) (f : (κ → Ω) → (κ → Ω) → ℝ) :
    (pi p).avg (fun A => (pi q).avg (f A)) =
    (pi (patch I p q)).avg fun A => (pi (patch I q p)).avg fun B =>
      f (patch I A B) (patch I B A) := by
  let r := fun u : (κ → Ω) × (κ → Ω) => f u.1 u.2 * (pi q).pm u.2 * (pi p).pm u.1
  have hr := (Equiv.sum_comp (splice I) r).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hr
  simp only [avg,sum_mul]
  apply hr.trans
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  change f (patch I A B) (patch I B A) * (pi q).pm (patch I B A) *
    (pi p).pm (patch I A B) = _
  rw [mul_assoc,mul_assoc]
  congr 1
  simp only [pi,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ I <;> simp [patch,h,mul_comm]

theorem pi_mix (p : κ → Law Ω) (q : κ → Ω → Law T) (f : (κ → T) → ℝ) :
    (pi (fun i => (p i).mix (q i))).avg f =
      (pi p).avg fun A => (pi fun i => q i (A i)).avg f := by
  simp only [avg,pi,mix,sum_mul]
  rw [sum_comm]
  have he (Y : κ → T) : (∏ i, ∑ a, (q i a).pm (Y i)*(p i).pm a) =
      ∑ A : κ → Ω, ∏ i, (q i (A i)).pm (Y i) * (p i).pm (A i) :=
    Fintype.prod_sum _
  simp only [← prod_mul_distrib,he,mul_sum,mul_assoc]

end Law

end

section

variable {κ Ω T : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype T]

namespace Law

variable (p q : κ → Law Ω) {I J : Finset κ} {f h : (κ → Ω) → ℝ}

theorem pi_patch (I : Finset κ) (f : (κ → Ω) → ℝ) :
    (pi (patch I p q)).avg f =
      (pi p).avg (fun A => (pi q).avg fun B => f (patch I A B)) := by
  rw [shuffle I p q (fun A B => f (patch I A B))]
  have he (A B : κ → Ω) : patch I (patch I A B) (patch I B A) = A := by
    ext i;by_cases h : i ∈ I <;> simp [patch,h]
  simp only [he,const]

theorem pi_refresh (I : Finset κ) (f : (κ → Ω) → ℝ) :
    (pi p).avg (fun A => (pi p).avg fun B => f (patch I A B)) =
      (pi p).avg f := by
  rw [← pi_patch,show patch I p p = p by ext;simp [patch]]

theorem pi_local (hf : Knows I f) (he : ∀ i ∈ I, p i = q i) :
    (pi p).avg f = (pi q).avg f := by
  have hp : patch I p q = q := by
    ext i
    by_cases h : i ∈ I
    · exact (patch_yes h p q).trans (he i h)
    exact patch_no h _ _
  rw [← hp,pi_patch]
  simp only [hf.patch_eq,const]

theorem pi_indep (hd : Disjoint I J) (hf : Knows I f) (hh : Knows J h) :
    (pi p).avg (fun A => f A*h A) = (pi p).avg f * (pi p).avg h := by
  rw [← pi_refresh p I (fun A => f A*h A)]
  have he (A B : κ → Ω) : h (patch I A B) = h B :=
    hh _ _ fun _ hi => patch_no (disjoint_left.mp hd.symm hi) _ _
  simp only [hf.patch_eq,he,smul,mul]

theorem pi_update (i : κ) (f : (κ → Ω) → ℝ) :
    (pi p).avg f = (pi p).avg fun A => (p i).avg fun a => f (Function.update A i a) := by
  rw [← pi_refresh p {i}ᶜ f]
  have he (A B : κ → Ω) : patch {i}ᶜ A B = Function.update A i (B i) := by
    ext j
    by_cases h : j=i <;> simp [patch,h]
  simp only [he]
  exact congrArg (pi p).avg (funext fun A => pi_one p i (fun a => f (Function.update A i a)))

theorem pi_fixed (A : κ → Ω) (f : (κ → Ω) → ℝ) :
    (pi (fun i => unit (A i))).avg f = f A := by
  simp [avg,pi,unit,prod_ite_zero,← funext_iff,mul_ite]

end Law

end

end BH

end
