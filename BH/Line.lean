module

public import BH.Sectors

/-!
# Walk on the line and on a periodic cube
-/

@[expose] public section
noncomputable section

/-!
## The line walk, its Poisson representation and sharp ratio bounds
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

abbrev Coord (L : ℕ) := ZMod (L+3)

def poisson (t : ℝ) (n : ℕ) := Real.exp (-t) * (t^n / n.factorial)

def incrementLaw (t : ℝ) (z : ℕ × ℕ) := poisson t z.1 * poisson t z.2

def gap (z : ℕ × ℕ) : ℤ := (z.1:ℤ) - z.2

def skellam (t : ℝ) (n : ℕ) := ∑' k : ℕ, poisson t (k+n) * poisson t k

theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

variable {t : ℝ}

theorem poisson_nn (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisson t k := by
  unfold poisson
  positivity

theorem poisson_pos (ht : 0 < t) (k : ℕ) : 0 < poisson t k := by
  unfold poisson
  positivity

theorem poisson_step (t : ℝ) (k : ℕ) :
    (k+1:ℝ)*poisson t (k+1) = t*poisson t k := by
  rw [poisson,poisson,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have hp := Nat.factorial_pos k
  field_simp

theorem incrementLaw_sum (ht : 0 ≤ t) : HasSum (incrementLaw t) 1 := by
  have h := poisson_sum t
  have hn : 0 ≤ poisson t := poisson_nn ht
  unfold incrementLaw
  simpa only [one_mul] using h.mul h (h.summable.mul_of_nonneg h.summable hn hn)

theorem incrementLaw_nn (ht : 0 ≤ t) (z : ℕ × ℕ) : 0 ≤ incrementLaw t z :=
  mul_nonneg (poisson_nn ht _) (poisson_nn ht _)

theorem skellam_sum (ht : 0 ≤ t) (n : ℕ) :
    HasSum (fun k => poisson t (k+n) * poisson t k) (skellam t n) :=
  ((incrementLaw_sum ht).summable.comp_injective
    (i := fun k => (k+n,k)) (fun _ _ h => (Prod.mk.inj h).2)).hasSum

theorem skellam_pos (ht : 0 < t) (n : ℕ) : 0 < skellam t n :=
  (skellam_sum ht.le n).summable.tsum_pos (fun _ => mul_nonneg (poisson_nn ht.le _) (poisson_nn ht.le _)) 0
    (mul_pos (poisson_pos ht _) (poisson_pos ht _))

theorem skellam_nn (ht : 0 ≤ t) (n : ℕ) : 0 ≤ skellam t n :=
  tsum_nonneg fun _ => mul_nonneg (poisson_nn ht _) (poisson_nn ht _)

def gapSlots (z : ℤ) : ℕ ≃ (gap ⁻¹' {z}) where
  toFun k := ⟨(k+z.toNat,k+(-z).toNat),show (↑(k+z.toNat:ℕ):ℤ)-↑(k+(-z).toNat:ℕ) = z by omega⟩
  invFun p := p.1.1-z.toNat
  left_inv k := Nat.add_sub_cancel _ _
  right_inv p := by
    rcases p with ⟨⟨a,b⟩,hp⟩
    change (a:ℤ)-b = z at hp
    apply Subtype.ext
    exact Prod.ext (show a-z.toNat+z.toNat=a by omega)
      (show a-z.toNat+(-z).toNat=b by omega)

theorem gap_mass (t : ℝ) (z : ℤ) :
    ∑' p : (gap ⁻¹' {z}), incrementLaw t p = skellam t z.natAbs := by
  rw [← (gapSlots z).tsum_eq,skellam]
  apply tsum_congr
  intro k
  change poisson t (k+z.toNat) * poisson t (k+(-z).toNat) = _
  rcases le_total 0 z with h|h
  · rw [show z.toNat = z.natAbs by omega,show (-z).toNat=0 by omega,Nat.add_zero]
  · rw [show (-z).toNat = z.natAbs by omega,show z.toNat=0 by omega,Nat.add_zero,mul_comm]

theorem skellam_total {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun z : ℤ => skellam t z.natAbs) 1 := by
  simpa only [gap_mass] using (incrementLaw_sum ht).tsum_fiberwise gap

theorem skellam_step {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (n+1:ℝ)*skellam t (n+1) + t*skellam t (n+2) = t*skellam t n := by
  let f := fun k : ℕ => (k:ℝ)*(poisson t (k+(n+1))*poisson t k)
  have hh : HasSum f (t*skellam t (n+2)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one,show f 0 = 0 by simp [f],sub_zero]
    apply HasSum.congr_fun ((skellam_sum ht (n+2)).mul_left t)
    intro k
    unfold f
    rw [Nat.cast_add_one,show k+1+(n+1) = k+(n+2) by omega]
    linarith only [congrArg (fun x => poisson t (k+(n+2))*x) (poisson_step t k)]
  refine HasSum.unique (HasSum.add ((skellam_sum ht (n+1)).mul_left _) hh) ?_
  apply HasSum.congr_fun ((skellam_sum ht n).mul_left _)
  intro k
  unfold f
  have h := congrArg (fun x => x * poisson t k) (poisson_step t (k+n))
  rw [Nat.cast_add,add_assoc k n 1] at h
  linarith only [h]

def stepRatio (t : ℝ) (n : ℕ) := Real.exp (-Real.arsinh (n/(2*t)))

theorem stepRatio_pos (t : ℝ) (n : ℕ) : 0 < stepRatio t n := Real.exp_pos _

theorem stepRatio_eq (t : ℝ) (n : ℕ) :
    stepRatio t n = Real.sqrt (1+(n/(2*t))^2) - n/(2*t) := by
  have hh := Real.sinh_arsinh (n/(2*t))
  rw [Real.sinh_eq,Real.exp_arsinh] at hh
  unfold stepRatio
  linarith only [hh]

theorem stepRatio_mul (ht : 0 < t) (n : ℕ) :
    (n+t*stepRatio t n)*stepRatio t n = t := by
  have hh := Real.sinh_arsinh (n/(2*t))
  rw [Real.sinh_eq,div_eq_div_iff (by norm_num) (by positivity)] at hh
  rw [stepRatio]
  have he := Real.exp_add (Real.arsinh (n/(2*t))) (-Real.arsinh (n/(2*t)))
  rw [add_neg_cancel,Real.exp_zero] at he
  linarith only [congrArg (fun x => x*Real.exp (-Real.arsinh (n/(2*t)))) hh,
    congrArg (fun x => x*t) he]

theorem stepRatio_lip (ht : 0 < t) (n : ℕ) :
    t*stepRatio t n ≤ t*stepRatio t (n+2)+1 := by
  rw [stepRatio_eq,stepRatio_eq,Nat.cast_add,Nat.cast_ofNat]
  have hh := Real.sqrt_le_sqrt (add_le_add_right
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (show (n:ℝ) ≤ n+2 by linarith) (show 0 ≤ 2*t by positivity)) 2)
    1)
  have he (x : ℝ) : t*(x/(2*t)) = x/2 := by field_simp
  linarith only [he n,he (n+2),mul_le_mul_of_nonneg_left hh ht.le]

theorem stepRatio_far (ht : 0 < t) {n : ℕ} (hn : t^2 ≤ n) :
    t*stepRatio t n ≤ 1 := by
  have hh := stepRatio_mul ht n
  have hp := stepRatio_pos t n
  have he : n*stepRatio t n ≤ t := by linarith only [hh,mul_nonneg ht.le (sq_nonneg (stepRatio t n))]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,mul_le_mul_of_nonneg_right hn hp.le]

theorem skellam_high (ht : 0 < t) (n : ℕ)
    (h : t*stepRatio t n * skellam t (n+1) ≤ skellam t (n+1) + t*skellam t (n+2)) :
    skellam t (n+1) ≤ stepRatio t n * skellam t n := by
  have hu := skellam_step ht.le n
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+t*stepRatio t n from by
    have := stepRatio_pos t n
    positivity)
  linarith only [h,hu,congrArg (fun x => x*skellam t n) (stepRatio_mul ht n)]

theorem skellam_low (ht : 0 < t) (n : ℕ)
    (h : skellam t (n+2) ≤ stepRatio t (n+1)*skellam t (n+1)) :
    stepRatio t (n+1)*skellam t n ≤ skellam t (n+1) := by
  have hh := stepRatio_mul ht (n+1)
  rw [Nat.cast_add_one] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1+t*stepRatio t (n+1) from by
    have := stepRatio_pos t (n+1)
    positivity)
  linarith only [mul_le_mul_of_nonneg_left h ht.le,skellam_step ht.le n,
    congrArg (fun x => x*skellam t n) hh]

theorem skellam_ratios (ht : 0 < t) (n : ℕ) :
    stepRatio t (n+1)*skellam t n ≤ skellam t (n+1) ∧
    skellam t (n+1) ≤ stepRatio t n * skellam t n := by
  have hf (k : ℕ) (hk : t^2 ≤ k) : skellam t (k+1) ≤ stepRatio t k * skellam t k := by
    apply skellam_high ht
    apply le_add_of_le_of_nonneg _ (mul_nonneg ht.le (skellam_nn ht.le _))
    exact mul_le_of_le_one_left (skellam_nn ht.le _) (stepRatio_far ht hk)
  obtain ⟨k,hk⟩ := exists_nat_gt (t^2+n)
  have hn : n ≤ k := by exact_mod_cast (by linarith [sq_nonneg t] : (n:ℝ) ≤ k)
  have hu : t^2 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) n]
  clear hk
  induction hn using Nat.decreasingInduction with
  | self =>
    exact ⟨skellam_low ht _ (hf _ (by rw [Nat.cast_add_one]; linarith)),hf k hu⟩
  | of_succ m _ ih =>
    refine ⟨skellam_low ht m ih.2,skellam_high ht m ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (stepRatio_lip ht m) (skellam_nn ht.le (m+1)),
      mul_le_mul_of_nonneg_left ih.1 ht.le]

end BH

end

/-!
## Discrete Gaussian envelopes from a continued fraction
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

theorem rate_cap {r b : ℝ} (hr : 0 ≤ r) {f d : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t)
    (h : ∀ t ∈ Set.Icc 0 r, d t ≤ b) : f r ≤ f 0 + r*b := by
  have hh : AntitoneOn (fun t => f t - t*b) (Set.Icc 0 r) := by
    have he (t : ℝ) := (hd t).sub ((hasDerivAt_id' t).mul_const b)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).hasDerivWithinAt) ?_
    intro t ht
    simpa only [one_mul,sub_nonpos] using h t (interior_subset ht)
  simpa only [zero_mul,sub_zero,sub_le_iff_le_add] using
    hh (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr

theorem asinh_top {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have hh := rate_cap (b := 1) hx (fun z => Real.hasDerivAt_arsinh z)
    (fun t _ => inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
      (le_add_of_nonneg_right (sq_nonneg t))))
  simpa using hh

theorem asinh_bottom {x b : ℝ} (hx : 0 ≤ x)
    (ht : b^2*(1+x^2) ≤ 1) : b*x ≤ Real.arsinh x := by
  have hh (z : ℝ) (hz : z ∈ Set.Icc 0 x) : -(Real.sqrt (1+z^2))⁻¹ ≤ -b := by
    rw [neg_le_neg_iff,← one_div,le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow]
    linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 2) (sq_nonneg b)]
  have hu := rate_cap hx (fun z => (Real.hasDerivAt_arsinh z).neg) hh
  simp only [Pi.neg_apply,Real.arsinh_zero] at hu
  linarith only [hu]

variable {t : ℝ}

theorem stepRatio_le_one (ht : 0 < t) (n : ℕ) : stepRatio t n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.arsinh_nonneg_iff.mpr (by positivity)))

theorem skellam_decr (ht : 0 < t) : Antitone (skellam t) :=
  antitone_nat_of_succ_le fun n => (skellam_ratios ht n).2.trans
    (mul_le_of_le_one_left (skellam_nn ht.le _) (stepRatio_le_one ht n))

theorem skellam_min (ht : 0 < t) (n : ℕ) :
    skellam t 0 * Real.exp (-(n:ℝ)*(n+1)/(4*t)) ≤ skellam t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : -(n+1:ℝ)*(n+1+1)/(4*t) = -(n+1)/(2*t) + (-(n:ℝ)*(n+1)/(4*t)) := by
      field_simp
      ring
    rw [Nat.cast_add_one,he,Real.exp_add,mul_left_comm]
    apply le_trans _ (skellam_ratios ht n).1
    apply mul_le_mul _ ih (mul_nonneg (skellam_nn ht.le _) (Real.exp_pos _).le)
      (stepRatio_pos _ _).le
    rw [stepRatio,Nat.cast_add_one,neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (asinh_top (by positivity)))

theorem skellam_max (ht : 0 < t) {n : ℕ} {b : ℝ}
    (hb : b^2*(1+(n/(2*t))^2) ≤ 1) :
    skellam t n ≤ skellam t 0 * Real.exp (-b*n*(n-1)/(4*t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : b^2*(1+(n/(2*t))^2) ≤ 1 := by
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
      exact add_le_add_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by simp) (by positivity)) _) _
    have he : -b*(n+1:ℝ)*(n+1-1)/(4*t) = -(b*(n/(2*t)))+(-b*n*(n-1)/(4*t)) := by
      field_simp
      ring
    rw [Nat.cast_add_one,he,Real.exp_add,mul_left_comm]
    apply (skellam_ratios ht n).2.trans
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (asinh_bottom (by positivity) h))) (ih h)
      (skellam_nn ht.le _) (Real.exp_pos _).le

theorem skellam_exponential (ht : 0 < t) {u a : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hw : a ≤ Real.arsinh u) (n : ℕ) :
    skellam t n ≤ skellam t 0 * Real.exp ((2*u*t+1-n)*a) := by
  induction n with
  | zero =>
    exact le_mul_of_one_le_right (skellam_nn ht.le _) (Real.one_le_exp_iff.mpr
      (by rw [Nat.cast_zero,sub_zero]; positivity))
  | succ n ih =>
    rcases le_total (n:ℝ) (2*u*t) with hn|hn
    · apply (skellam_decr ht (Nat.zero_le _)).trans
      exact le_mul_of_one_le_right (skellam_nn ht.le _) (Real.one_le_exp_iff.mpr
        (mul_nonneg (by rw [Nat.cast_add_one]; linarith) ha))
    have hs : stepRatio t n ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (neg_le_neg (hw.trans (Real.arsinh_le_arsinh.mpr
        ((le_div_iff₀ (by positivity)).mpr (by linarith only [hn])))))
    apply (skellam_ratios ht n).2.trans
    apply (mul_le_mul hs ih (skellam_nn ht.le _) (Real.exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add,Nat.cast_add_one]
    exact le_of_eq (by congr 2; ring)

theorem skellam_exponential' (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) (n : ℕ) :
    skellam t n ≤ skellam t 0 * Real.exp ((4*a*t+1-n)*a) := by
  have hs := asinh_bottom (x := 2*a) (b := 1/2) (by positivity) (by nlinarith)
  rw [show (4:ℝ)*a = 2*(2*a) by ring]
  exact skellam_exponential ht ha (by positivity) (by linarith) _

def curve (b : ℝ) (n : ℕ) := Real.exp (-b*n^2)

theorem curve_sum {b : ℝ} (hb : 0 < b) : Summable (curve b) := by
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _
    (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hb))
  intro n
  apply Real.exp_le_exp.mpr
  have hh : (n:ℝ) ≤ n^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

theorem curve_gaussian {b : ℝ} (hb : 0 < b) :
    Real.sqrt (Real.pi / b)/2 ≤ ∑' n, curve b n ∧
    (∑' n, curve b n) ≤ 1+Real.sqrt (Real.pi / b)/2 := by
  have hm : AntitoneOn (fun x : ℝ => Real.exp (-b*x^2)) (Set.Ici 0) := by
    intro x hx y _ he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx he _)
      (neg_nonpos.mpr hb.le))
  have hh := hm.integral_le_tsum (curve_sum hb) (fun _ _ => (Real.exp_pos _).le)
  have ht := hm.tsum_le_integral (integrable_exp_neg_mul_sq hb).integrableOn
    (fun _ _ => (Real.exp_pos _).le)
  rw [integral_gaussian_Ioi] at hh ht
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero] at ht
  exact ⟨hh,ht⟩

theorem even_sum {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum (fun z : ℤ => f z.natAbs) a) :
    HasSum f ((a+f 0)/2) := by
  have hs : Summable f := hf.summable.comp_injective Int.ofNat_injective
  have hg := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  simp only [Finset.sum_range_one] at hg
  have ht : (fun x : ℤ => Int.rec f (fun n => f (n+1)) x) = (fun z => f z.natAbs) := by
    funext x
    cases x <;> rfl
  have hx := hs.hasSum.int_rec hg
  rw [ht] at hx
  exact hs.hasSum_iff.mpr (by linarith only [hf.unique hx])

theorem central_upper {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (4*Real.pi*t)-3)*skellam t 0 ≤ 1 := by
  let b := 1/(4*t)
  have hb : 0 < b := by unfold b; positivity
  have hh := even_sum (skellam_total ht.le)
  have hs := (hasSum_nat_add_iff' 1).mpr (curve_sum hb).hasSum
  rw [sum_range_one,show curve b 0 = 1 by simp [curve]] at hs
  have he (n : ℕ) : skellam t 0 * curve b (n+1) ≤ skellam t n := by
    apply le_trans _ (skellam_min ht _)
    apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le _)
    rw [curve,Real.exp_le_exp,Nat.cast_add_one]
    unfold b
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx := hasSum_le he (hs.mul_left _) hh
  have hg := (curve_gaussian hb).1
  rw [show Real.pi/b = 4*Real.pi*t by unfold b; field_simp] at hg
  linarith only [hx,mul_le_mul_of_nonneg_right hg (skellam_nn ht.le 0)]

end BH

end

/-!
## Normalizing the Gaussian comparison and controlling its remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

theorem exp_inv_gap {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1/x := by
  have hh : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hh),Real.exp_neg]
  have ht := Real.exp_pos x
  field_simp
  linarith only [Real.add_one_le_exp x]

theorem exp_nat_lower (n : ℕ) : 2^n ≤ Real.exp n := by
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

theorem tiny_tail :
    Real.exp (-15) * (1 - Real.exp (-1/1250))⁻¹ ≤ 1 := by
  have ht := exp_inv_gap (x := 1/1250) (by norm_num)
  rw [neg_div,Real.exp_neg 15,inv_mul_le_iff₀ (Real.exp_pos _)]
  have hh := exp_nat_lower 15
  norm_num at hh
  linarith only [ht,hh]

theorem skellam_far {t : ℝ} (ht : 250000 ≤ t) (n : ℕ) :
    skellam t (n+1) ≤ skellam t 0 *
      (curve ((4999/5000)/(4*t)) n + Real.exp (-15) * Real.exp (-1/1250)^n) := by
  have hp : 0 < t := by linarith
  rw [mul_add]
  rcases le_total ((n:ℝ)+1) (t/25) with hn|hn
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (skellam_nn hp.le 0) (by positivity))
    have ha : ((n+1:ℕ):ℝ)/(2*t) ≤ 1/50 := by
      rw [div_le_iff₀ (by positivity),Nat.cast_add_one]
      linarith
    have he : (4999/5000:ℝ)^2*(1+(((n+1:ℕ):ℝ)/(2*t))^2) ≤ 1 := by
      linarith only [pow_le_pow_left₀ (by positivity) ha 2]
    apply (skellam_max hp he).trans
    apply mul_le_mul_of_nonneg_left _ (skellam_nn hp.le 0)
    rw [curve,Real.exp_le_exp,Nat.cast_add_one]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · apply le_add_of_nonneg_of_le (mul_nonneg (skellam_nn hp.le _) (Real.exp_pos _).le)
    apply (skellam_exponential' hp (a := 1/250) (by norm_num) (by norm_num) (n+1)).trans
    apply mul_le_mul_of_nonneg_left _ (skellam_nn hp.le 0)
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add_one]
    linarith

theorem central_lower {t : ℝ} (ht : 250000 ≤ t) :
    1 ≤ (Real.sqrt (4*Real.pi*t/(4999/5000))+5)*skellam t 0 := by
  have hp : 0 < t := by linarith
  let b := (4999/5000)/(4*t)
  have hb : 0 < b := by unfold b; positivity
  have hh := (hasSum_nat_add_iff' 1).mpr (even_sum (skellam_total hp.le))
  rw [sum_range_one] at hh
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-1/1250)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have hx := hasSum_le (skellam_far ht) hh (((curve_sum hb).hasSum.add
    (hs.mul_left (Real.exp (-15)))).mul_left (skellam t 0))
  have hg := (curve_gaussian hb).2
  rw [show Real.pi/b = 4*Real.pi*t/(4999/5000) by unfold b; field_simp] at hg
  linarith only [hx,mul_le_mul_of_nonneg_right hg (skellam_nn hp.le 0),
    mul_le_mul_of_nonneg_left tiny_tail (skellam_nn hp.le 0)]

theorem central_band {t : ℝ} (ht : 250000 ≤ t) :
    281/1000 ≤ skellam t 0 * Real.sqrt t ∧ skellam t 0 * Real.sqrt t ≤ 283/1000 := by
  have hp : 0 < t := by linarith
  have hv : 500 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith only [ht])
  have hh : Real.sqrt (4*Real.pi*t/(4999/5000)) ≤ 3546/1000 * Real.sqrt t := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hp.le]
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hp.le,hp]⟩
  have hu : 3544/1000*Real.sqrt t ≤ Real.sqrt (4*Real.pi*t) := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hp.le,hp]
  have hs := skellam_nn hp.le 0
  constructor
  · linarith only [central_lower ht,mul_le_mul_of_nonneg_right hh hs,
      mul_le_mul_of_nonneg_right hv hs]
  · linarith only [central_upper hp,mul_le_mul_of_nonneg_right hu hs,
      mul_le_mul_of_nonneg_right hv hs]

theorem central_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : skellam t n ≤ 1 := by
  have h := skellam_total ht
  simpa using (h.summable.le_tsum (n:ℤ) (fun z _ => skellam_nn ht z.natAbs)).trans_eq h.tsum_eq

theorem central_all {t : ℝ} (ht : 0 < t) (n : ℕ) :
    skellam t n * Real.sqrt (1+t) ≤ 2 := by
  rcases le_total t 3 with h|h
  · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (central_one ht.le n)).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have hv : 3+Real.sqrt (1+t) ≤ Real.sqrt (4*Real.pi*t) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le ht.le,h,
      Real.sq_sqrt (by positivity : 0 ≤ 1+t),sq_nonneg (Real.sqrt (1+t)-2)]
  apply (mul_le_mul_of_nonneg_right (skellam_decr ht (Nat.zero_le n)) (Real.sqrt_nonneg _)).trans
  linarith only [central_upper ht,mul_le_mul_of_nonneg_right hv (skellam_nn ht.le 0)]

end BH

end

/-!
## Poisson clocks and exact periodization on the cubic torus
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

open NormedSpace
open scoped Matrix.Norms.L2Operator

def slide (a : Site L) : Orb L := Matrix.of fun x y => if x+a = y then 1 else 0

theorem slide_zero (L : ℕ) : slide (0 : Site L) = 1 := by
  ext x y
  simp [slide,Matrix.one_apply]

theorem slide_add (a b : Site L) : slide a * slide b = slide (a+b) := by
  ext x y
  simp only [slide,Matrix.mul_apply,of_apply,ite_mul,zero_mul,one_mul,sum_ite_eq,
    mem_univ,ite_true,add_assoc]

theorem slide_pow (a : Site L) (n : ℕ) : slide a ^ n = slide (n • a) := by
  induction n with
  | zero => rw [pow_zero,zero_smul,slide_zero]
  | succ n ih => rw [pow_succ,ih,slide_add,add_smul,one_smul]

def turn (a : Site L) := slide a - 1

theorem turn_comm (a b : Site L) : Commute (turn a) (turn b) :=
  Commute.sub_left (Commute.sub_right (show Commute (slide a) (slide b) from by
    rw [Commute,SemiconjBy,slide_add,slide_add,add_comm]) (Commute.one_right _)) (Commute.one_left _)

def roll (a : Site L) (t : ℝ) := exp (t • turn a)

theorem roll_sum (a x y : Site L) (t : ℝ) :
    HasSum (fun n => poisson t n * slide (n • a) x y) (roll a t x y) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • slide a)).mapL
    (entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  rw [roll,turn,smul_sub,sub_eq_add_neg,← neg_smul,scalar_shift,Matrix.smul_apply,smul_eq_mul]
  apply (hs.mul_left (Real.exp (-t))).congr_fun
  intro n
  change _ = Real.exp (-t) * ((n.factorial : ℝ)⁻¹ • (t • slide a)^n) x y
  rw [smul_pow,slide_pow,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,poisson,
    div_eq_mul_inv]
  ring

def stripe (a : Site L) := turn a + turn (-a)

theorem stripe_comm (a b : Site L) : Commute (stripe a) (stripe b) :=
  ((turn_comm a b).add_right (turn_comm a (-b))).add_left
    ((turn_comm (-a) b).add_right (turn_comm (-a) (-b)))

def rail (a : Site L) (t : ℝ) := exp (t • stripe a)

theorem rail_pair (a : Site L) (t : ℝ) : rail a t = roll a t * roll (-a) t := by
  rw [rail,stripe,smul_add,Matrix.exp_add_of_commute _ _ (((turn_comm _ _).smul_left _).smul_right _)]
  rfl

theorem positive_series_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ k, 0 ≤ g k) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

theorem roll_nn {t : ℝ} (ht : 0 ≤ t) (u v w : Site L) (n : ℕ) :
    0 ≤ poisson t n * slide (n • u) v w := by
  apply mul_nonneg (poisson_nn ht _)
  rw [slide,of_apply]
  split <;> norm_num

theorem roll_pair_sum {t : ℝ} (ht : 0 ≤ t) (u v x z y : Site L) :
    HasSum (fun p : ℕ × ℕ =>
      (poisson t p.1 * slide (p.1 • u) x z) * (poisson t p.2 * slide (p.2 • v) z y))
      (roll u t x z * roll v t z y) :=
  @positive_series_pair ℕ ℕ (fun n => poisson t n * slide (n • u) x z)
    (fun n => poisson t n * slide (n • v) z y) (roll u t x z) (roll v t z y)
    (roll_sum u x z t) (roll_sum v z y t)
    (roll_nn ht u x z) (roll_nn ht v z y)

theorem rail_sum {t : ℝ} (ht : 0 ≤ t) (a x y : Site L) :
    HasSum (fun p => incrementLaw t p * slide (gap p • a) x y) (rail a t x y) := by
  have he := hasSum_sum (s := univ)
    (f := fun z (p : ℕ × ℕ) => (poisson t p.1 * slide (p.1 • a) x z) *
      (poisson t p.2 * slide (p.2 • (-a)) z y))
    (a := fun z => roll a t x z * roll (-a) t z y) (fun z _ => roll_pair_sum ht a (-a) x z y)
  rw [rail_pair,Matrix.mul_apply]
  refine he.congr_fun ?_
  intro p
  rw [gap,sub_smul,natCast_zsmul,natCast_zsmul,sub_eq_add_neg,← smul_neg,← slide_add,
    Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [incrementLaw]
  exact mul_mul_mul_comm _ _ _ _

def periodic (L : ℕ) (t : ℝ) (z : Coord L) :=
  ∑' n : ℤ, if (n : Coord L) = z then skellam t n.natAbs else 0

variable {t : ℝ}

theorem periodic_sum (L : ℕ) (ht : 0 ≤ t) : ∑ z, periodic L t z = 1 := by
  have h := ((skellam_total ht).tsum_fiberwise (fun n : ℤ => (n : Coord L))).tsum_eq
  simpa only [tsum_fintype,_root_.tsum_subtype _ (fun n : ℤ => skellam t n.natAbs),Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,
    periodic] using h

theorem periodic_hasSum (ht : 0 ≤ t) (z : Coord L) :
    HasSum (fun n : ℤ => if (n : Coord L) = z then skellam t n.natAbs else 0) (periodic L t z) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (skellam_total ht).summable
  · intro i
    split <;> simp [skellam_nn ht]
  · intro i
    split <;> simp [skellam_nn ht]

theorem periodic_lift (ht : 0 ≤ t) (n : ℤ) :
    skellam t n.natAbs ≤ periodic L t n := by
  have hh := periodic_hasSum ht (n : Coord L)
  have he := hh.summable.le_tsum n (fun i _ => by split <;> simp [skellam_nn ht])
  simpa only [ite_true] using he.trans_eq hh.tsum_eq

theorem periodic_pos (ht : 0 < t) (z : Coord L) :
    0 < periodic L t z := by
  have hh := (skellam_pos ht _).trans_le (periodic_lift (L := L) ht.le (z.val:ℤ))
  rwa [Int.cast_natCast,ZMod.natCast_zmod_val] at hh

theorem rail_int (ht : 0 ≤ t) (a x y : Site L) :
    HasSum (fun n : ℤ => skellam t n.natAbs * slide (n • a) x y) (rail a t x y) := by
  apply ((rail_sum ht a x y).tsum_fiberwise gap).congr_fun
  intro n
  rw [← gap_mass,← tsum_mul_right]
  apply tsum_congr
  intro p
  rw [show gap p = n from p.2]

theorem rail_step (ht : 0 ≤ t) (j : Axis) (x y : Site L) :
    rail (step L j) t x y = ∑ z, periodic L t z * slide (Pi.single j z) x y := by
  have h := (rail_int ht (step L j) x y).tsum_fiberwise (fun n : ℤ => (n : Coord L))
  rw [← h.tsum_eq,tsum_fintype]
  refine sum_congr rfl fun z _ => ?_
  have he (n : ℤ) : n • step L j = Pi.single j (n : Coord L) := by
    rw [step,← Pi.single_smul,zsmul_eq_mul,mul_one]
  rw [periodic,_root_.tsum_subtype _ (fun n : ℤ => skellam t n.natAbs * slide (n • step L j) x y),← tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,he]
  split_ifs with hn <;> simp [hn]

end BH

end

/-!
## Separation of coordinates and image sums
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem stripe_sum (L : ℕ) :
    -lap L = stripe (step L 0) + stripe (step L 1) + stripe (step L 2) := by
  ext x y
  simp only [lap,neighbors,Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,of_apply,Axis,Fin.sum_univ_three,stripe,turn,slide,sub_eq_add_neg]
  ring

theorem walk_rail (L : ℕ) (t : ℝ) :
    walk L t = rail (step L 0) t * rail (step L 1) t * rail (step L 2) t := by
  rw [walk,thermal,neg_smul,← smul_neg,stripe_sum,smul_add,smul_add,
    Matrix.exp_add_of_commute _ _ ((((stripe_comm _ _).smul_left t).smul_right t).add_left
      (((stripe_comm _ _).smul_left t).smul_right t)),
    Matrix.exp_add_of_commute _ _ (((stripe_comm _ _).smul_left t).smul_right t)]
  rfl

theorem rail_vec {t : ℝ} (ht : 0 ≤ t) (j : Axis) (f : Landscape L) (x : Site L) :
    (rail (step L j) t *ᵥ f) x = ∑ z, periodic L t z * f (x + Pi.single j z) := by
  simp only [mulVec,dotProduct,rail_step ht,Finset.sum_mul]
  rw [sum_comm]
  simp [slide,ite_mul]

theorem three_eq (x y : Site L) (a b c : Coord L) :
    x + Pi.single 0 a + Pi.single 1 b + Pi.single 2 c = y ↔
      c = (y-x) 2 ∧ b = (y-x) 1 ∧ a = (y-x) 0 := by
  constructor
  · rintro rfl
    simp [Axis]
  · rintro ⟨rfl,rfl,rfl⟩
    funext j
    fin_cases j <;> simp [Axis]

theorem walk_product {t : ℝ} (ht : 0 ≤ t) (x y : Site L) :
    walk L t x y = ∏ j, periodic L t ((y-x) j) := by
  have he := congrArg (fun M : Orb L => (M *ᵥ Pi.single y (1:ℝ)) x) (walk_rail L t)
  simp only [← Matrix.mulVec_mulVec,rail_vec ht,Pi.single_apply,three_eq,ite_and,
    mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] at he
  simp only [mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] at he
  simpa only [Axis,Fin.prod_univ_three,mul_assoc] using he

theorem periodic_series {t : ℝ} (ht : 0 ≤ t) (a : ℤ) :
    HasSum (fun k : ℤ => skellam t (a + ((L+3:ℕ):ℤ)*k).natAbs) (periodic L t a) := by
  let S := (fun n : ℤ => (n : Coord L)) ⁻¹' {(a : Coord L)}
  let e : ℤ ≃ S := {
    toFun := fun k => ⟨a + (↑(L+3:ℕ):ℤ) * k, show (↑(a+↑(L+3:ℕ)*k:ℤ) : Coord L) = a by
      rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]⟩
    invFun := fun z => (z.1-a)/↑(L+3:ℕ)
    left_inv := by
      intro k
      change (a + ↑(L+3:ℕ)*k-a)/↑(L+3:ℕ) = k
      rw [add_comm,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by positivity)]
    right_inv := by
      intro z
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub a z.1 (L+3)).mp
        (show (z.1 : Coord L) = a from z.2).symm
      apply Subtype.ext
      change a + ↑(L+3:ℕ)*((z.1-a)/↑(L+3:ℕ)) = z.1
      rw [Int.mul_ediv_cancel' h]
      abel }
  have hs : Summable (fun n : S => skellam t n.1.natAbs) :=
    (skellam_total ht).summable.subtype _
  have he : (∑' n : S, skellam t n.1.natAbs) = periodic L t a := by
    rw [_root_.tsum_subtype S (fun n : ℤ => skellam t n.natAbs)]
    simp only [S,Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,periodic]
  exact e.hasSum_iff.mpr (hs.hasSum_iff.mpr he)

theorem walk_strict {t : ℝ} (ht : 0 < t) (x y : Site L) :
    0 < walk L t x y := by
  rw [walk_product ht.le]
  exact prod_pos fun _ _ => periodic_pos ht _

end BH

end

/-!
## Periodic images and the minimal lift
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem both_ends {f : ℤ → ℝ} {M : ℝ} (hf : HasSum f M) {b : ℕ → ℝ} {c : ℝ}
    (hc : HasSum b c) (h : ∀ n : ℤ, ∀ k : ℕ, n.natAbs = k+1 → f n ≤ b k) :
    M ≤ f 0 + 2*c := by
  let F : ℤ → ℝ := fun n => if n = 0 then f 0 else b (n.natAbs - 1)
  have hh : HasSum F ((f 0+c)+(f 0+c) - F 0) := by
    apply HasSum.of_nat_of_neg
    · apply HasSum.zero_add
      apply hc.congr_fun
      intro n
      unfold F
      rw [ite_eq_right (by omega)]
      congr 1
    · apply HasSum.zero_add
      apply hc.congr_fun
      intro n
      unfold F
      rw [ite_eq_right (by omega)]
      congr 1
  have hle := hasSum_le (f := f) (g := F) (fun n => by
    unfold F
    split_ifs with hn
    · simp [hn]
    · apply h
      omega) hf hh
  rw [show F 0 = f 0 by simp [F]] at hle
  linarith only [hle]

theorem image_dist (a n : ℤ) {k : ℕ} (ha : 2*a.natAbs ≤ L+3) (hn : n.natAbs = k+1) :
    (L+3:ℝ)*k+(L+3:ℝ)/2 ≤ (a + ((L+3:ℕ):ℤ)*n).natAbs := by
  have hh := Int.natAbs_sub_le (a + ((L+3:ℕ):ℤ)*n) a
  rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,hn,mul_add,mul_one] at hh
  have hc : 2*((L+3)*k)+(L+3) ≤ 2*(a + ((L+3:ℕ):ℤ)*n).natAbs := by omega
  have he : 2*((L+3:ℝ)*k)+(L+3) ≤ 2*(a + ((L+3:ℕ):ℤ)*n).natAbs := by exact_mod_cast hc
  linarith only [he]

theorem periodic_bound {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) {a : ℤ} (ha : 2*a.natAbs ≤ L+3) :
    periodic L t a ≤ skellam t a.natAbs + skellam t 0 * Real.exp (-600) := by
  have hp : 0 < h := by linarith
  let b := skellam t 0 * Real.exp (-610)
  have hb : 0 ≤ b := mul_nonneg (skellam_nn ht.le 0) (Real.exp_pos _).le
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left b
  have hu := both_ends (periodic_series (L := L) ht.le a) hs
  have he (n : ℤ) (k : ℕ) (hn : n.natAbs = k+1) :
      skellam t (a + ((L+3:ℕ):ℤ)*n).natAbs ≤ b*(1/2)^k := by
    have hd := image_dist a n ha hn
    have hv := skellam_exponential' ht (a := 3/h) (by positivity)
      ((div_le_iff₀ hp).mpr (by linarith)) (a + ((L+3:ℕ):ℤ)*n).natAbs
    apply hv.trans
    have hc : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith only [Real.exp_one_gt_d9]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hc k) hb)
    unfold b
    rw [← Real.exp_nat_mul,mul_assoc (skellam t 0),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (skellam_nn ht.le _)
    apply Real.exp_le_exp.mpr
    field_simp
    linarith only [ht',mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_right hl hp.le, mul_le_mul_of_nonneg_right hl
        (show 0 ≤ h*k by positivity),mul_le_mul_of_nonneg_right hh hp.le,
      show 0 ≤ (k:ℝ)*h^2 by positivity,hp]
  have hx := hu he
  rw [mul_zero,add_zero] at hx
  apply hx.trans
  rw [show (-600:ℝ) = -610+10 by norm_num,Real.exp_add,← mul_assoc (skellam t 0)]
  change _ ≤ _ + b*Real.exp 10
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 10) hb,hb]

def radius (a : Coord L) := a.valMinAbs.natAbs

theorem radius_bound (a : Coord L) : 2*radius a ≤ L+3 := by
  unfold radius
  have := ZMod.natAbs_valMinAbs_le a
  omega

theorem radius_cast (z : Coord L) : (z.valMinAbs : Coord L) = z :=
  ((ZMod.valMinAbs_spec z z.valMinAbs).mp rfl).1.symm

theorem radius_min (L : ℕ) (a : ℤ) : radius (a : Coord L) ≤ a.natAbs := by
  by_cases h : 2*a.natAbs < L+3
  · unfold radius
    rw [(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,show a*2 ∈ Set.Ioc (-↑(L+3:ℕ)) ↑(L+3:ℕ) from by
      constructor <;> omega⟩]
  have := radius_bound (a : Coord L)
  omega

theorem radius_add (x y : Coord L) : radius (x+y) ≤ radius x + radius y := by
  have h := radius_min L (x.valMinAbs + y.valMinAbs)
  rw [Int.cast_add,radius_cast,radius_cast] at h
  exact h.trans (Int.natAbs_add_le _ _)

theorem radius_neg (x : Coord L) : radius (-x) = radius x := by
  have h (z : Coord L) : radius (-z) ≤ radius z := by
    have hh := radius_min L (-z.valMinAbs)
    rw [Int.cast_neg,radius_cast,Int.natAbs_neg] at hh
    exact hh
  exact le_antisymm (h _) (by simpa only [neg_neg] using h (-x))

theorem periodic_lower {t : ℝ} (ht : 0 ≤ t) (z : Coord L) :
    skellam t (radius z) ≤ periodic L t z := by
  simpa only [radius_cast,radius] using periodic_lift (L := L) ht z.valMinAbs

theorem periodic_upper {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (z : Coord L) :
    periodic L t z ≤ skellam t (radius z) + skellam t 0 * Real.exp (-600) := by
  simpa only [radius_cast,radius] using periodic_bound hh hl ht ht' (radius_bound z)

theorem periodic_all {h t : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (ht : 0 < t)
    (ht' : t ≤ 4*h^2) (z : Coord L) :
    periodic L t z ≤ 10001/10000 * skellam t 0 := by
  apply (periodic_upper hh hl ht ht' z).trans
  have he : Real.exp (-600) ≤ 1/10000 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_trans _ (Real.exp_le_exp.mpr (by norm_num : ((14:ℕ):ℝ) ≤ 600))
    exact le_trans (by norm_num) (exp_nat_lower 14)
  linarith only [skellam_decr ht (Nat.zero_le (radius z)),
    mul_le_mul_of_nonneg_left he (skellam_nn ht.le 0)]

end BH

end

/-!
## A lower bound for the contribution of the smoothed donor
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem period_sparse (L : ℕ) {t : ℝ} (ht : 0 < t) :
    periodic L t 0 ≤ skellam t 0 + 2/(L+3:ℝ) := by
  let e := (Nat.divModEquiv (L+3)).symm
  have hs := even_sum (skellam_total ht.le)
  have hs' := e.hasSum_iff.mpr hs
  have hm := hs'.prod_fiberwise (fun k => hasSum_fintype
    (fun i : Fin (L+3) => skellam t (e (k,i))))
  have he := both_ends (periodic_series (L := L) ht.le 0) (hm.div_const (L+3:ℝ))
  have hh (n : ℤ) (k : ℕ) (hn : n.natAbs = k+1) :
      skellam t (0+((L+3:ℕ):ℤ)*n).natAbs ≤
        (∑ i : Fin (L+3), skellam t (e (k,i))) / (L+3:ℝ) := by
    rw [le_div_iff₀ (by positivity),zero_add,Int.natAbs_mul,Int.natAbs_natCast,hn]
    have hk := sum_le_sum (s := univ) (f := fun _ : Fin (L+3) =>
      skellam t ((L+3)*(k+1))) (g := fun i => skellam t (e (k,i))) fun i _ =>
        skellam_decr ht (by
          simp only [e,Nat.divModEquiv_symm_apply,mul_add,mul_one,Nat.mul_comm (L+3) k]
          omega)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      mul_comm] at hk
    exact hk
  have hh' := he hh
  simp only [Int.cast_zero,mul_zero,zero_add,Int.natAbs_zero] at hh'
  apply hh'.trans
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [le_hasSum hs 0 (fun i _ => skellam_nn ht.le i)]

end BH

end
