module

public import BH.Sectors

/-!
# Exponential tests stopped at an occupation threshold

Selected finite-volume lemmas adapted from `cubic-bose-hubbard-bec-lean`
(`BH.LocalDensity`), omitting the small-coupling scale arguments.
-/

@[expose] public section
noncomputable section

/-!
## Dirichlet cost of an exponential test in the occupation basis
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem tier_nonneg (x y : Labels L N) : 0 ≤ tier N (neighbors L) x y := by
  rw [tier,Matrix.sum_apply]
  refine sum_nonneg fun i _ => ?_
  rw [slot_entry]
  split
  · exact neighbors_nonneg _ _
  exact le_rfl

theorem tier_sym (x y : Labels L N) :
    tier N (neighbors L) x y = tier N (neighbors L) y x := by
  have he : (neighbors L)ᵀ = neighbors L := by
    ext u v
    rw [transpose_apply,neighbors_symm]
  rw [← transpose_apply (tier N (neighbors L)) x y,tier_transpose,he]

theorem mult_acts (v : Fock L N → ℝ) : Acts (diagonal (fun X => v (pack X))) (diagonal v) := by
  rw [acts_iff]
  intro f
  funext X
  rw [B_diag,mulVec_diagonal]

def driftTest (g : ℝ) (w : Landscape L) (v : Field L N) :=
  diagonal v * ad (externalRaw N g w) (diagonal v)

theorem driftTest_sym (g : ℝ) (w : Landscape L) (v : Field L N) (X Y : Labels L N) :
    driftTest g w v X Y + driftTest g w v Y X =
      tier N (neighbors L) X Y * (v X - v Y)^2 := by
  simp only [driftTest,ad,diagonal_mul,Matrix.sub_apply,mul_diagonal,
    externalRaw,diagonal_apply]
  by_cases h : X = Y
  · rw [h]
    ring
  rw [tier_sym Y]
  simp only [h, Ne.symm h, ite_false]
  ring

theorem driftTest_bound (g : ℝ) (w : Landscape L) (v f : Field L N) :
    2 * (f ⬝ᵥ driftTest g w v *ᵥ f) ≤
      ∑ X, (∑ i, ∑ y, neighbors L (X i) y * (v X - v (Function.update X i y))^2) * f X ^ 2 := by
  have hn (X Y : Labels L N) : 0 ≤ driftTest g w v X Y + driftTest g w v Y X := by
    rw [driftTest_sym]
    exact mul_nonneg (tier_nonneg _ _) (sq_nonneg _)
  apply (sym_row_bound _ f hn).trans
  simp only [driftTest_sym]
  refine le_of_eq (sum_congr rfl fun X _ => congrArg (· * f X ^ 2) ?_)
  exact tier_vec (neighbors L) (fun Y => (v X - v Y)^2) X

theorem drift_average (g β : ℝ) (w : Landscape L) (v D : Fock L N → ℝ)
    (h : ∀ X : Labels L N,
      (∑ i, ∑ y, neighbors L (X i) y * (v (pack X) - v (pack (Function.update X i y)))^2) ≤
      2 * D (pack X)) :
    (Gibbs (extH N g w) β * (diagonal v * ad (extH N g w) (diagonal v))).trace ≤
      testAvg g β w D := by
  have he := ((mult_acts v).product ((external_acts N g w).comm (mult_acts v))).half g β w
  rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,← he,testAvg, Gibbs,Matrix.smul_mul,
    trace_smul,smul_eq_mul,← diagonal_half]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
  refine sum_le_sum fun m _ => ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  apply (driftTest_bound g w (fun X => v (pack X)) (halfCol g β w m)).trans
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h X) (sq_nonneg _)

theorem exp_square {x : ℝ} (h : x ≤ 1/2) : (1-Real.exp x)^2 ≤ 4*x^2 := by
  have hl := Real.add_one_le_exp x
  rcases le_total x 0 with hx|hx
  · have hu : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    nlinarith
  have he := (le_div_iff₀ (by linarith : 0 < 1-x)).mp
    (Real.exp_bound_div_one_sub_of_interval hx (by linarith))
  have hu : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem count_change (w : Landscape L) (X : Labels L N) (i : Fin N) (y : Site L) :
    countW w (pack (Function.update X i y)) = countW w (pack X) + (w y-w (X i)) := by
  rw [count_labels,count_labels,← sub_eq_iff_eq_add',← sum_sub_distrib,Fintype.sum_eq_single i]
  · rw [Function.update_self]
  intro k hk
  rw [Function.update_of_ne hk,sub_self]

end BH

end

/-!
## Exponential lower-tail bound by variational comparison in the same N sector
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem weighted_change (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (w : Landscape L)
    (v : Fock L N → ℝ) (μ : ℝ) :
    let A := extH N g (0 : Landscape L)
    let D := extH N g w
    let C := diagonal v
    (1+β*μ) * testAvg g β (0 : Landscape L) (fun m => v m ^ 2) ≤
      β * ((Gibbs A β * (C * ad A C)).trace +
        testAvg g β (0 : Landscape L) (fun m => v m ^ 2 * countW w m)) +
      Real.exp (β * (μ + pot A β - pot D β)) * testAvg g β w (fun m => v m ^ 2) := by
  intro A D C
  have hh := Gibbs_change (ext_symm N g 0) (ext_symm N g w) C hβ μ
  have hc : Cᵀ = C := diagonal_transpose _
  have he : C*C = diagonal (fun m => v m ^ 2) := by simp only [C,diagonal_mul_diagonal,sq]
  have hd : C * (D * C - C * A) = C * ad A C +
      diagonal (fun m => v m ^ 2 * countW w m) := by
    have hw : D = A + diagonal (countW w) := ext_field _ _ _
    rw [hw,add_mul,add_sub_right_comm,mul_add, ad]
    rw [show C = diagonal v from rfl, diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 2
    funext m
    ring
  rw [hc,he,hd,mul_add,trace_add] at hh
  exact hh

theorem testAvg_le (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L)
    (v : Fock L N → ℝ) {c : ℝ} (hc : ∀ m, v m ≤ c) : testAvg g β w v ≤ c := by
  rw [testAvg_diag]
  apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hc m) (Gibbs_pos_diag g hβ w m)).trans
  rw [← sum_mul]
  change (Gibbs (extH N g w) β).trace * c ≤ _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul]

theorem decay_compare (f d : ℝ → ℝ) (h : ∀ r, HasDerivAt f (d r) r)
    (hf : f 0 ≤ 1) {b c a : ℝ} (ha : 0 ≤ a) (hac : a ≤ b) (hc : 0 ≤ c)
    (ht : ∀ r ∈ Set.Icc 0 a, (1+b*c)*f r ≤ -b*d r + Real.exp (-(b*c))) :
    f a ≤ Real.exp (-(a*c)) := by
  let u := fun r => f r * Real.exp (r*c)
  have hd (r) : HasDerivAt u (d r * Real.exp (r*c) + f r * (Real.exp (r*c) * c)) r := by
    simpa only [one_mul] using! (h r).mul (((hasDerivAt_id' r).mul_const c).exp)
  have hcon : ContinuousOn u (Set.Icc 0 a) := fun r _ => (hd r).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hcon
  rw [isMaxOn_iff] at hm
  suffices hu : u t ≤ 1 by
    have hh := (hm a (Set.right_mem_Icc.mpr ha)).trans hu
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hh
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0]
    simpa [u] using hf
  have he := min_left (f := -u) h0 (fun r hr =>
    neg_le_neg (hm r ⟨hr.1,hr.2.trans ht'.2⟩)) (hd t).neg
  have hp : 0 ≤ d t + f t * c := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (t*c))
    linarith only [he]
  have hg : f t ≤ Real.exp (-(t*c)) := by
    apply le_trans _ (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (ht'.2.trans hac) hc)))
    linarith only [ht t ht',mul_nonneg (ha.trans hac) hp]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hg
  exact hg

def canonicalProb (g T : ℝ) (E : Fock L N → Prop) :=
  ∑ m, if E m then state L N g T m m else 0

end BH

end

/-!
## Upper deviations by a bounded exponential test at fixed particle number
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def stopped (p : Landscape L) (K r : ℝ) (m : Fock L N) :=
  Real.exp (r * min (countW p m) K)

def stoppedMean (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => stopped p K r m ^ 2)

def stoppedSlope (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => stopped p K r m ^ 2 * min (countW p m) K)

theorem stopped_deriv (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :
    HasDerivAt (stoppedMean N g β p K) (2 * stoppedSlope N g β p K r) r := by
  unfold stoppedMean stoppedSlope
  simp only [testAvg_diag,stopped,mul_sum]
  apply HasDerivAt.fun_sum
  intro m _
  have hd := (((hasDerivAt_id' r).mul_const (min (countW p m) K)).exp.pow 2).const_mul
    (Gibbs (extH N g (0 : Landscape L)) β m m)
  convert hd using 1
  ring

theorem stopped_init (N : ℕ) (g β : ℝ) (p : Landscape L) (K : ℝ) :
    stoppedMean N g β p K 0 = 1 := by
  simp only [stoppedMean,testAvg_diag,stopped,zero_mul,Real.exp_zero,one_pow,mul_one]
  exact Gibbs_trace (ext_symm _ _ _) _

theorem stopped_step {a r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (p : Landscape L) (K : ℝ) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (X : Labels L N) (i : Fin N) (y : Site L) :
    (stopped p K r (pack X) - stopped p K r (pack (Function.update X i y)))^2 ≤
      stopped p K r (pack X)^2 * (4*a^2*(p (X i)-p y)^2) := by
  let d := min (countW p (pack (Function.update X i y))) K - min (countW p (pack X)) K
  have hd : |d| ≤ |p y - p (X i)| := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [count_change,add_sub_cancel_left,sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  have he : |r*d| ≤ a * |p y - p (X i)| := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul hra hd (abs_nonneg _) (hr.trans hra)
  have hu : stopped p K r (pack (Function.update X i y)) = stopped p K r (pack X) * Real.exp (r*d) := by
    rw [stopped,stopped,← Real.exp_add,← mul_add]
    unfold d
    rw [add_sub_cancel]
  rw [hu,← mul_one_sub,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (exp_square ((le_abs_self _).trans (he.trans (hp _ _)))).trans
  have hm := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow a,sq_abs,sub_sq_comm] at hm
  linarith only [hm]

theorem stopped_cost {a r d : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) (K : ℝ) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    (X : Labels L N) :
    (∑ i, ∑ y, neighbors L (X i) y * (stopped p K r (pack X) -
        stopped p K r (pack (Function.update X i y)))^2) ≤
    2 * (stopped p K r (pack X)^2 * (-d * min (countW p (pack X)) K - countW w (pack X))) := by
  have hh : (∑ i, ∑ y, neighbors L (X i) y * (stopped p K r (pack X) -
        stopped p K r (pack (Function.update X i y)))^2) ≤
      stopped p K r (pack X)^2 * (4*a^2* ∑ i, fgrad p (X i)) := by
    simp only [fgrad,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
    apply (mul_le_mul_of_nonneg_left (stopped_step hr hra p K hp X i y)
      (neighbors_nonneg _ _)).trans
    exact le_of_eq (by ring)
  apply hh.trans
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs := sum_le_sum (s := univ) fun i _ => hw (X i)
  simp only [sum_add_distrib,← mul_sum,← count_labels] at hs
  rw [count_labels (fgrad p)] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (min_le_left (countW p (pack X)) K) hd]

theorem stopped_exp (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a r d : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) {K : ℝ} (hk : 0 ≤ K) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    (C E : ℝ) (hC : β * (-d*C + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) +
        2*a*K ≤ E) :
    (1 - β*d*C)*stoppedMean N g β p K r + β*d*stoppedSlope N g β p K r ≤ Real.exp E := by
  let v := stopped p K r (L := L) (N := N)
  let A := extH N g (0 : Landscape L)
  let P := testAvg g β (0 : Landscape L) (fun m => v m ^ 2 * countW w m)
  have hh := weighted_change N g hb w v (-d*C)
  have ht := drift_average g β 0 v (fun m => v m ^ 2 * (-d * min (countW p m) K - countW w m))
    (stopped_cost hr hra hd p K hp w hw)
  have he : testAvg g β (0 : Landscape L)
      (fun m => v m ^ 2 * (-d * min (countW p m) K - countW w m)) =
      -d * stoppedSlope N g β p K r - P := by
    simp only [stoppedSlope,P,v,testAvg_diag,mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at ht
  have hu : Real.exp (β * (-d*C + pot A β - pot (extH N g w) β)) *
      testAvg g β w (fun m => v m ^ 2) ≤ Real.exp E := by
    have hv : testAvg g β w (fun m => v m ^ 2) ≤ Real.exp (2*a*K) := by
      apply testAvg_le g hb.le
      intro m
      rw [show v m = Real.exp _ by rfl,sq,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (min_le_right (countW p m) K) hr,
        mul_le_mul_of_nonneg_right hra hk]
    apply (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    exact hC
  unfold stoppedMean
  unfold P A v at *
  linarith only [hh,hu,mul_le_mul_of_nonneg_left ht hb.le]

theorem growth_compare (f d : ℝ → ℝ) (h : ∀ r, HasDerivAt f (d r) r)
    (hf : f 0 ≤ 1) {b c a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ r ∈ Set.Icc 0 a, (1-b*c)*f r + b*d r ≤ 1) :
    f a ≤ Real.exp (a*c) := by
  let u := fun r => f r * Real.exp (-(r*c))
  have hd (r) : HasDerivAt u (d r * Real.exp (-(r*c)) + f r * (Real.exp (-(r*c)) * (-c))) r := by
    simpa only [one_mul] using! (h r).mul (((hasDerivAt_id' r).mul_const c).neg.exp)
  have hcon : ContinuousOn u (Set.Icc 0 a) := fun r _ => (hd r).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hcon
  rw [isMaxOn_iff] at hm
  suffices hu : u t ≤ 1 by
    have hh := (hm a (Set.right_mem_Icc.mpr ha)).trans hu
    unfold u at hh
    rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hh
    exact hh
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0]
    simpa [u] using hf
  have he := min_left (f := -u) h0 (fun r hr =>
    neg_le_neg (hm r ⟨hr.1,hr.2.trans ht'.2⟩)) (hd t).neg
  have hp : 0 ≤ d t - f t * c := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (-(t*c)))
    linarith only [he]
  have hg : f t ≤ 1 := by linarith only [ht t ht',mul_nonneg hb hp]
  unfold u
  exact (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans
    (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht'.1 hc)))

theorem stopped_probability (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (p : Landscape L)
    (a K : ℝ) : Real.exp (2*a*K) * canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤
      stoppedMean N g β p K a := by
  rw [stoppedMean,testAvg_diag,ext_state L N g hb,canonicalProb,mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hp := Gibbs_pos_diag g hb.le (0 : Landscape L) m
  rw [ext_state L N g hb] at hp
  split_ifs with h
  · rw [stopped,min_eq_right h,sq,← Real.exp_add, show 2*a*K = a*K+a*K by ring,mul_comm]
  rw [mul_zero]
  exact mul_nonneg hp (sq_nonneg _)

theorem upper_deviation (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) {K : ℝ} (hk : 0 ≤ K) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    {C : ℝ} (hc : 0 ≤ C) (hC : β * (-d*C + pot (extH N g (0 : Landscape L)) β -
        pot (extH N g w) β) + 2*a*K ≤ 0) :
    canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤ Real.exp (-2*a*(K-C)) := by
  have hg := growth_compare (stoppedMean N g β p K) _ (stopped_deriv N g β p K)
    (stopped_init N g β p K).le ha (show 0 ≤ β*d/2 by positivity)
    (show 0 ≤ 2*C by positivity) (by
      intro r hr
      have hh := stopped_exp N g hb hr.1 hr.2 hd p hk hp w hw C 0 hC
      rw [Real.exp_zero] at hh
      linarith only [hh])
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*a*K))
  rw [← Real.exp_add,show 2*a*K + -2*a*(K-C) = a*(2*C) by ring]
  exact (stopped_probability N g hb p a K).trans hg

end BH

end
/-!
## Lower deviations for compact test functions with an integrated gradient bound
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem count_neg (p : Landscape L) (m : Fock L N) : countW (-p) m = -countW p m := by
  simp only [countW, Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem fgrad_neg (p : Landscape L) (x : Site L) : fgrad (-p) x = fgrad p x := by
  simp only [fgrad,Pi.neg_apply,neg_sub_neg,sub_sq_comm (p x)]

theorem lower_deviation (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ha' : a ≤ β*d/2)
    (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ d * p x)
    {C : ℝ} (hc : 0 ≤ C) (hC : 2*d*C ≤
      pot (extH N g w) β - pot (extH N g (0 : Landscape L)) β) :
    canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ C/2) ≤ Real.exp (-(a*C)) := by
  have hp' (x y) : a * |(-p) y - (-p) x| ≤ 1/2 := by
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
    exact hp y x
  have hw' (x) : 2*a^2 * fgrad (-p) x + w x ≤ -d * (-p) x := by
    rw [fgrad_neg,Pi.neg_apply,neg_mul_neg]
    exact hw x
  have hi : β * (-d * (-C) + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) +
      2*a*0 ≤ -(β*d*C) := by linarith only [mul_le_mul_of_nonneg_left hC hb.le]
  have hh := decay_compare (stoppedMean N g β (-p) 0) _ (stopped_deriv N g β (-p) 0)
    (stopped_init N g β (-p) 0).le ha ha' (show 0 ≤ 2*C by positivity) (by
      intro r hr
      have hh := stopped_exp N g hb hr.1 hr.2 hd (-p) (le_refl 0) hp' w hw' (-C) _ hi
      rw [show β*d/2*(2*C) = β*d*C by ring]
      linarith only [hh])
  have hs : Real.exp (-(a*C)) *
      canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ C/2) ≤ stoppedMean N g β (-p) 0 a := by
    rw [stoppedMean,testAvg_diag,ext_state L N g hb,canonicalProb,mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hq := Gibbs_pos_diag g hb.le (0 : Landscape L) m
    rw [ext_state L N g hb] at hq
    split_ifs with hm
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hq
      rw [stopped,count_neg,min_eq_left (neg_nonpos.mpr (countW_nonneg hn m)),
        sq,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hm ha]
    rw [mul_zero]
    exact mul_nonneg hq (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(a*C)))
  rw [← Real.exp_add,show -(a*C) + -(a*C) = -(a*(2*C)) by ring]
  exact hs.trans hh


end BH

end
