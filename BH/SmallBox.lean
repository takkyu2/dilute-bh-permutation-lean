module

public import BH.Packets

/-!
# Local energy, smoothing and the small-box maximum principle

Selected finite-volume lemmas adapted from `cubic-bose-hubbard-bec-lean`
(`BH.LocalDensity`), omitting the small-coupling scale arguments.
-/

@[expose] public section
noncomputable section

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem removal {g ω r β M : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (hr : 0 ≤ r) (hβ : r < β) (h : ∀ y, occupationMean N g β w y ≤ M)
    (x : Site L) (μ : ℝ) :
    (β-r) * ((lap L *ᵥ occupationMean (N+1) g β w) x / 2 + siteCost (N+1) g β w x -
      (μ+ω)*occupationMean (N+1) g β w x) ≤
      Real.exp (β*increment N g β w - (β-r)*μ + ω*r) * (walk L r x x + M) := by
  have hp := hr.trans_lt hβ
  have hh := Gibbs_remove (ext_symm (N+1) g w) (ext_symm N g w) (ann N x) hp r μ
  change (1 - (β-r)*μ) * meanOp (N+1) g β w ((ann N x)ᵀ * ann N x) +
    (β-r)*meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w x) ≤
    Real.exp (β*increment N g β w - (β-r)*μ) * _ at hh
  rw [cre_ann,show meanOp (N+1) g β w (hop (N+1) x x) = occupationMean (N+1) g β w x from rfl,
    siteCost_eq] at hh
  rw [Real.exp_add,mul_assoc]
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_left
    (reverse_bound hg w hw hr hβ.le h x) (Real.exp_pos _).le))
  have hs := occupationMean_pos (N+1) g hp.le w x
  linarith only [hs,mul_le_mul_of_nonneg_right (hw x)
    (mul_nonneg (sub_nonneg.mpr hβ.le) hs)]

theorem removal_bound {g u β r M : ℝ} (hg : 0 ≤ g) (hu : 0 < u)

    (w : Landscape L) (hw : ∀ x, -(u/10000) ≤ w x)
    (hr : 0 ≤ r) (hr' : u*r ≤ 1) (hb : 2^17 ≤ β*u)
    (h : ∀ y, occupationMean N g β w y ≤ M)
    (hi : increment N g β w ≤ 1001/1000 * u) (x : Site L) :
    (lap L *ᵥ occupationMean (N+1) g β w) x / 2 + siteCost (N+1) g β w x ≤
    1003/1000 * u * occupationMean (N+1) g β w x +
      u/10^7 * (walk L r x x + M) := by
  have hβ : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β*u) hu.le
  have hs : r < β := lt_of_mul_lt_mul_right (by linarith : r*u < β*u) hu.le
  have hm := removal hg w hw hr hs h x (1002/1000 * u)
  let e := β*increment N g β w - (β-r)*(1002/1000*u) + u/10000*r
  have he : e ≤ -100 := by
    unfold e
    linarith only [hb,hr',mul_le_mul_of_nonneg_left hi hβ.le]
  have he' : Real.exp e ≤ (β-r) * (u/10^7) := by
    rw [← neg_neg e,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hd : (1:ℝ)/100 ≤ (β-r)*(u/10^7) := by linarith only [hb,hr']
    linarith only [he,mul_le_mul_of_nonneg_left hd (Real.exp_pos (-e)).le,Real.add_one_le_exp (-e)]
  have hn := occupationMean_pos (N+1) g hβ.le w x
  have hd := add_nonneg (walk_nonneg hr x x) ((occupationMean_pos _ _ hβ.le _ _).trans (h x))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  unfold e at he'
  linarith only [hm,mul_le_mul_of_nonneg_right he' hd,
    mul_nonneg (sub_nonneg.mpr hs.le) (mul_nonneg hu.le hn)]

end BH

end
/-!
## Reverse Poincaré inequality and second differences for the periodic lattice
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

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

theorem diffuse_low {r b : ℝ} (hr : 0 ≤ r) {f : Landscape L}
    (hf : ∀ x, (lap L *ᵥ f) x ≤ b) (x : Site L) : f x ≤ diffuse r f x + r*b := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 r) : - - diffuse t (lap L *ᵥ f) x ≤ b := by
    simpa only [neg_neg,diffuse_const] using diffuse_mono ht.1 (g := fun _ => b) hf x
  have hm := rate_cap hr (fun t => (diffuse_deriv t f x).neg) hh
  simp only [Pi.neg_apply,diffuse_zero] at hm
  linarith only [hm]

theorem diffuse_lap (t : ℝ) (f : Landscape L) :
    diffuse t (lap L *ᵥ f) = lap L *ᵥ diffuse t f := by
  rw [diffuse,diffuse,mulVec_mulVec,mulVec_mulVec,walk,thermal_comm (lap_symm _)]

theorem lap_square (f : Landscape L) (x : Site L) :
    (lap L *ᵥ (fun y => f y^2)) x - 2*f x*(lap L *ᵥ f) x = -fgrad f x := by
  rw [lap_vec,lap_vec,fgrad,neighbors_apply x (fun y => (f x - f y)^2)]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  ring

theorem diffuse_square {r : ℝ} (hr : 0 ≤ r) (f : Landscape L) (x : Site L) :
    diffuse r f x ^ 2 ≤ diffuse r (fun y => f y^2) x := by
  have hh := sum_nonneg (s := univ) fun y _ => mul_nonneg (walk_nonneg hr x y)
    (sq_nonneg (f y - diffuse r f x))
  simp only [sub_sq, mul_add,mul_sub, sum_add_distrib,sum_sub_distrib, ← mul_assoc (walk _ _ _ _) _ (diffuse r f x),
    mul_left_comm (walk _ _ _ _) 2,
    ← mul_sum,← sum_mul,walk_row] at hh
  simp only [diffuse,mulVec,dotProduct] at *
  linarith only [hh]

theorem diff_step (t : ℝ) (f : Landscape L) (x a : Site L) :
    diffuse t (fun y => f (y+a) - f y) x = diffuse t f (x+a) - diffuse t f x := by
  rw [diffuse_shift]
  simp only [diffuse,mulVec,dotProduct,mul_sub,sum_sub_distrib]

theorem fgrad_step (f : Landscape L) (x : Site L) (j : Axis) :
    (f (x+step L j)-f x)^2 ≤ fgrad f x := by
  rw [fgrad,neighbors_apply x (fun y => (f x - f y)^2),sub_sq_comm]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (single_le_sum (f := fun k => (f x-f (x+step L k))^2 + (f x-f (x-step L k))^2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j))

theorem diffuse_energy (r t : ℝ) (f : Landscape L) (x : Site L) :
    HasDerivAt (fun s => diffuse (r-s) (fun y => diffuse s f y^2) x)
      (-diffuse (r-t) (fgrad (diffuse t f)) x) t := by
  let p (s : ℝ) (y : Site L) := diffuse s f y^2
  let d (y : Site L) := 2 * diffuse t f y * (-(lap L *ᵥ diffuse t f) y)
  have hd (y : Site L) : HasDerivAt (fun s => p s y) (d y) t := by
    simpa only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,diffuse_lap,p,d] using
      (diffuse_deriv t f y).fun_pow 2
  have hh := diffuse_time r t hd x
  have he : lap L *ᵥ p t + d = -fgrad (diffuse t f) := by
    ext y
    rw [Pi.add_apply,Pi.neg_apply,← lap_square]
    simp only [d,p,mul_neg,sub_eq_add_neg]
  rw [he, diffuse,mulVec_neg,Pi.neg_apply] at hh
  exact hh

theorem reverse_poincare {r : ℝ} (hr : 0 ≤ r) (f : Landscape L) (x : Site L) (j : Axis) :
    r*(diffuse r f (x+step L j) - diffuse r f x)^2 ≤
      diffuse r (fun y => f y^2) x - diffuse r f x ^ 2 := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      -diffuse (r-t) (fgrad (diffuse t f)) x ≤ -(diffuse r f (x+step L j) - diffuse r f x)^2 := by
    have ha := sub_nonneg.mpr ht.2
    have hm := (diffuse_square ha (fun y => diffuse t f (y+step L j)-diffuse t f y) x).trans
      (diffuse_mono ha (fun y => fgrad_step (diffuse t f) y j) x)
    rw [diff_step,← diffuse_add,sub_add_cancel] at hm
    exact neg_le_neg hm
  have he := rate_cap hr (fun t => diffuse_energy r t f x) hh
  rw [sub_self,sub_zero,diffuse_zero,diffuse_zero] at he
  linarith only [he]

theorem gradient_cap {r M : ℝ} (hr : 0 ≤ r) {f : Landscape L}
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M) (x : Site L) (j : Axis) :
    r*(diffuse r f (x+step L j) - diffuse r f x)^2 ≤ M^2/4 := by
  have hh := diffuse_mono hr (f := fun y => f y^2) (g := fun y => M*f y)
    (fun y => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu y) (hl y)) x
  rw [diffuse_constant] at hh
  linarith only [hh,reverse_poincare hr f x j,sq_nonneg (diffuse r f x - M/2)]

theorem diffuse_curvature {r M : ℝ} (hr : 0 < r) {f : Landscape L}
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M) (x : Site L) (j : Axis) :
    2 * diffuse r f x - diffuse r f (x+step L j) - diffuse r f (x-step L j) ≤ M / r := by
  let t := r/2
  have ht : 0 < t := half_pos hr
  let p (y : Site L) := diffuse t f (y+step L j) - diffuse t f y
  have hh := reverse_poincare ht.le p (x-step L j) j
  rw [sub_add_cancel] at hh
  have hm : t * diffuse t (fun y => p y^2) (x-step L j) ≤ M^2/4 := by
    rw [← diffuse_constant]
    exact (diffuse_mono ht.le (g := fun _ => M^2/4)
      (fun y => gradient_cap ht.le hl hu y j) _).trans (diffuse_const t _ _).le
  have hd := mul_le_mul_of_nonneg_left hh ht.le
  have he (y : Site L) : diffuse t p y = diffuse r f (y+step L j) - diffuse r f y := by
    rw [show r = t+t by exact (add_halves _).symm,diffuse_add]
    exact diff_step t (diffuse t f) _ _
  have hs := mul_nonneg ht.le (sq_nonneg (diffuse t p (x-step L j)))
  rw [he,he,sub_add_cancel] at hd
  rw [he,sub_add_cancel] at hs
  unfold t at hd hs hm
  rw [le_div_iff₀ hr]
  apply le_of_sq_le_sq _ ((hl x).trans (hu x))
  linarith only [hd,hs,hm]

end BH

end

/-!
## Recover a pointwise bound from averages on a periodic cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem first_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    f (x+k•a) - f (x+(k+1)•a) ≤ f x - f (x+a) + k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := h (x+(k+1)•a)
    rw [show x+(k+1)•a-a = x+k•a by rw [succ_nsmul,← add_assoc,add_sub_cancel_right],
      show x+(k+1)•a+a = x+(k+2)•a by rw [succ_nsmul a (k+1),add_assoc]] at hc
    rw [Nat.cast_succ]
    linarith only [ih,hc]

theorem long_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    f x - f (x+k•a) ≤ k * (f x - f (x+a)) + k*(k-1)*b/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,first_step_le h x k]

theorem central_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    2*f x - f (x+k•a) - f (x-k•a) ≤ k^2*b := by
  have h' (y : Site L) : 2*f y - f (y+ -a) - f (y- -a) ≤ b := by
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    linarith only [h y]
  have ht := long_step_le h' x k
  rw [smul_neg,← sub_eq_add_neg,← sub_eq_add_neg x] at ht
  linarith only [ht,long_step_le h x k,mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg (α := ℝ) k)]

def lineMean (n : ℕ) (a : Site L) (f : Landscape L) (x : Site L) :=
  (∑ i ∈ range n, f (x + i•a)) / n

theorem line_curvature {f : Landscape L} {b : ℝ} {n : ℕ} (hn : 0 < n) (a e : Site L)
    (h : ∀ x, 2*f x - f (x+e) - f (x-e) ≤ b) (x : Site L) :
    2*lineMean n a f x - lineMean n a f (x+e) - lineMean n a f (x-e) ≤ b := by
  rw [lineMean,lineMean,lineMean,← mul_div_assoc,← sub_div,← sub_div,div_le_iff₀ (by positivity),
    mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  have hh := sum_le_sum (s := range n) fun i _ => h (x+i•a)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
  simpa only [add_right_comm x e, show ∀ u, x-e+u = x+u-e by intro; abel] using hh

theorem line_center {f : Landscape L} {b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    {a : Site L} (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L)
    (i : ℕ) (hi : i ∈ range n) :
    2 * f x - f (x - (n/2)•a + i•a) - f (x + (n/2)•a - i•a) ≤ (n:ℝ)^2*b/4 := by
  have h' (k : ℕ) (hk : 2*k ≤ n) : 2*f x - f (x+k•a) - f (x-k•a) ≤ (n:ℝ)^2*b/4 := by
    apply (central_step_le h x k).trans
    rw [← div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_right _ hb
    have hc : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have := mem_range.mp hi
  rcases le_total (n/2) i with he|he
  · have ht := h' (i-n/2) (by omega)
    rw [sub_nsmul a he] at ht
    rw [show x-(n/2)•a+i•a = x+(i•a+ -((n/2)•a)) by abel,
      show x+(n/2)•a-i•a = x-(i•a+ -((n/2)•a)) by abel]
    exact ht
  have ht := h' (n/2-i) (by omega)
  rw [sub_nsmul a he, show x-((n/2)•a+ -(i•a)) = x-(n/2)•a+i•a by abel,
    show x+((n/2)•a+ -(i•a)) = x+(n/2)•a-i•a by abel] at ht
  linarith only [ht]

theorem line_mean_cap {f : Landscape L} {b M : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b)
    {a : Site L} (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b)
    (hm : ∀ x, lineMean n a f x ≤ M) (x : Site L) : f x ≤ M + n^2*b/8 := by
  have h₁ := hm (x - (n/2)•a)
  have h₂ := hm (x + (n/2)•a - (n-1)•a)
  rw [lineMean,div_le_iff₀ (by positivity)] at h₁ h₂
  rw [← sum_range_reflect] at h₂
  have he (i : ℕ) (hi : i ∈ range n) :
      f (x+(n/2)•a-(n-1)•a + (n-1-i)•a) = f (x+(n/2)•a - i•a) := by
    have := mem_range.mp hi
    rw [sub_nsmul a (show i ≤ n-1 by omega)]
    congr 1
    abel
  rw [sum_congr rfl he] at h₂
  have hh := sum_le_sum (s := range n) (line_center hb h x)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul _ (_ : ℝ)] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [h₁,h₂,hh]

def gridPt (L : ℕ) (p : ℕ × ℕ × ℕ) : Site L :=
  p.1 • step L 0 + p.2.1 • step L 1 + p.2.2 • step L 2

theorem grid_coord (p : ℕ × ℕ × ℕ) :
    gridPt L p 0 = p.1 ∧ gridPt L p 1 = p.2.1 ∧ gridPt L p 2 = p.2.2 := by
  simp [gridPt,step]

theorem grid_sum {n : ℕ} (hl : n ≤ L+3) (f : Site L → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, f (gridPt L (i,j,k)) =
      ∑ x ∈ cube L n, f x := by
  let S := range n ×ˢ range n ×ˢ range n
  have hv (p : ℕ × ℕ × ℕ) (hp : p ∈ S) :
      (gridPt L p 0).val = p.1 ∧ (gridPt L p 1).val = p.2.1 ∧ (gridPt L p 2).val = p.2.2 := by
    simp only [S,mem_product,mem_range] at hp
    obtain ⟨h0,h1,h2⟩ := grid_coord (L := L) p
    rw [h0,h1,h2]
    exact ⟨ZMod.val_natCast_of_lt (hp.1.trans_le hl), ZMod.val_natCast_of_lt (hp.2.1.trans_le hl),
      ZMod.val_natCast_of_lt (hp.2.2.trans_le hl)⟩
  have hi : Set.InjOn (gridPt L) S := by
    intro p hp q hq he
    obtain ⟨h0,h1,h2⟩ := hv p hp
    rw [he] at h0 h1 h2
    have h := hv q hq
    exact Prod.ext (h0.symm.trans h.1) (Prod.ext (h1.symm.trans h.2.1) (h2.symm.trans h.2.2))
  have he : S.image (gridPt L) = cube L n := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨h0,h1,h2⟩ := hv p hp
      simp only [S,mem_product,mem_range] at hp
      rw [cube_mem]
      intro j
      fin_cases j
      · exact h0.trans_lt hp.1
      · exact h1.trans_lt hp.2.1
      · exact h2.trans_lt hp.2.2
    rw [card_image_of_injOn hi,cube_card hl]
    simp only [S,card_product,card_range]
    exact le_of_eq (by ring)
  rw [← he,sum_image hi, sum_product]
  exact sum_congr rfl fun i _ => (sum_product _ _ (fun p => f (gridPt L (i,p)))).symm

def cubeSum (n : ℕ) (f : Landscape L) (a : Site L) := ∑ x ∈ cube L n, f (x+a)

theorem grid_means {n : ℕ} (hl : n ≤ L+3) (f : Landscape L) (a : Site L) :
    lineMean n (step L 0) (lineMean n (step L 1) (lineMean n (step L 2) f)) a =
      cubeSum n f a / n^3 := by
  simp only [lineMean, ← sum_div,cubeSum,← grid_sum hl,gridPt,add_assoc,add_comm a]
  ring

theorem cube_mean_cap {f : Landscape L} {b M : ℝ} {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3)
    (hb : 0 ≤ b) (h : ∀ j x, 2*f x - f (x+step L j) - f (x-step L j) ≤ b)
    (hm : ∀ a, cubeSum n f a ≤ M * n^3) (x : Site L) :
    f x ≤ M + 3*n^2*b/8 := by
  have hh (a : Site L) :
      lineMean n (step L 0) (lineMean n (step L 1) (lineMean n (step L 2) f)) a ≤ M := by
    rw [grid_means hl,div_le_iff₀ (by positivity)]
    exact hm a
  have hi := line_mean_cap hn hb (line_curvature hn _ _ (line_curvature hn _ _ (h 0))) hh
  have hj := line_mean_cap hn hb (line_curvature hn _ _ (h 1)) hi
  linarith only [line_mean_cap hn hb (h 2) hj x]

theorem diffuse_cube (n : ℕ) (r : ℝ) (f : Landscape L) (a : Site L) :
    cubeSum n (diffuse r f) a = diffuse r (cubeSum n f) a := by
  simp only [cubeSum,add_comm _ a,diffuse_shift r f a]
  simp only [diffuse,mulVec,dotProduct,cubeSum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm]

theorem pointwise_cap {f : Landscape L} {r b M S : ℝ} {n : ℕ}
    (hn : 0 < n) (hl : n ≤ L+3) (hr : 0 < r)
    (h₀ : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (h : ∀ x, (lap L *ᵥ f) x ≤ b)
    (hm : ∀ a, cubeSum n f a ≤ S * n^3) (x : Site L) :
    f x ≤ S + 3*n^2*(M/r)/8 + r*b := by
  apply (diffuse_low hr.le h x).trans
  refine add_le_add (cube_mean_cap hn hl (div_nonneg ((h₀ x).trans (hM x)) hr.le)
    (fun j y => diffuse_curvature hr h₀ hM y j) ?_ x) le_rfl
  intro a
  rw [diffuse_cube]
  exact (diffuse_mono hr.le (g := fun _ => S*n^3) hm a).trans (diffuse_const _ _ _).le

end BH

end

/-!
## Local on-site cost controls the mass of every translated dyadic cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def across (f : Field L N) (x y : Site L) :=
  ∑ i, ∑ X, (f (Function.update X i y) - f (Function.update X i x))^2

theorem thermal_hop (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    volume L * (total (extH N g w) β * oneBody N g β w x y) =
    ∑ m : Fock L N, ∑ i, ∑ X,
      halfCol g β w m (Function.update X i x) * halfCol g β w m (Function.update X i y) := by
  rw [oneBody,meanOp_factor]
  rw [mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) β).ne',Matrix.trace,mul_sum]
  exact sum_congr rfl fun m _ => hop_pair (thermal (extH N g w) (β/2) |>.col m)
    (thermal (extH N g w) (β/2) |>.col m) x y

theorem thermal_across (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    ∑ m : Fock L N, across (halfCol g β w m) x y =
    volume L * (total (extH N g w) β * spread N g β w x y) := by
  rw [spread,occupationMean,occupationMean,mul_sub,mul_add,mul_sub,mul_add,
    mul_left_comm _ 2,mul_left_comm (volume L) 2,thermal_hop,thermal_hop,thermal_hop]
  simp only [across,mul_sum,← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem moved_update (f : Field L N) (X : Labels L N) (i : Fin N) (x a : Site L) :
    moved f a (Function.update X i x) =
      f (Function.update (X + fun _ => a) i (x+a)) := by
  rw [Function.update_add,Function.update_eq_self]
  rfl

theorem moved_grad (f : Field L N) (n : ℕ) (a : Site L) (j : Axis) :
    volume L * (∑ i, localGrad n j i (moved f a)) =
    ∑ x, if internalEdge n j x then across f (x+a) (x+a+step L j) else 0 := by
  have he (X : Labels L N) (i : Fin N) (x : Site L) :
      Function.update X i x + delta i j = Function.update X i (x+step L j) := by
    have h := update_add (Function.update X i x) i (step L j)
    rw [Function.update_self, Function.update_idem] at h
    exact h.symm
  rw [mul_sum,← sum_filter]
  unfold across
  rw [sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun i _ => ?_
  rw [localGrad,sum_update i,sum_comm]
  simp only [Function.update_self,he,moved_update,add_right_comm _ (step L j) a,
    sum_ite_irrel,sum_const_zero,← sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_back _ (fun _ => a)]
  simp only [sub_add_cancel]

theorem moved_second_form (f : Field L N) (n : ℕ) (a : Site L) :
    volume L * secondForm (boxLap L n) (moved f a) =
    ∑ j, ∑ x, if internalEdge n j x then across f (x+a) (x+a+step L j) else 0 := by
  rw [second_boxLap,mul_sum]
  exact sum_congr rfl fun j _ => moved_grad f n a j

def edgeSum (n : ℕ) (F : Site L → Site L → ℝ) (a : Site L) :=
  ∑ j, ∑ x, if internalEdge n j x then F (x+a) (x+a+step L j) else 0

theorem thermal_internal (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, secondForm (boxLap L n) (moved (halfCol g β w m) a) =
    total (extH N g w) β * edgeSum n (spread N g β w) a := by
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [mul_sum,edgeSum]
  simp only [moved_second_form,← sum_filter,mul_sum,← thermal_across]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem edge_sides {F : Site L → Site L → ℝ} (hf : ∀ x y, F x y = F y x)
    (hp : ∀ x y, 0 ≤ F x y) {n : ℕ} (hl : n ≤ L+3) (a : Site L) (j : Axis) :
    2 * (∑ x, if internalEdge n j x then F (x+a) (x+a+step L j) else 0) ≤
      ∑ x ∈ cube L n, (F (x+a) (x+a+step L j) + F (x+a) (x+a-step L j)) := by
  rw [two_mul,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2.1)
      (fun _ _ _ => hp _ _)
  rw [← Equiv.sum_comp (Equiv.subRight (step L j))]
  have he (x : Site L) :
      F (x-step L j+a) (x-step L j+a+step L j) = F (x+a) (x+a-step L j) := by
    rw [hf,show x-step L j+a+step L j = x+a by abel,show x-step L j+a = x+a-step L j by abel]
  simp only [show ∀ x, (Equiv.subRight (step L j)) x = x-step L j from fun _ => rfl,he,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx =>
    ((back_iff x hl j).mp (mem_filter.mp hx).2).1) (fun _ _ _ => hp _ _)

theorem edgeSum_le (N : ℕ) (g β : ℝ) (w : Landscape L) {n : ℕ} (hl : n ≤ L+3)
    (a : Site L) : edgeSum n (spread N g β w) a + g*cubeSum n (contactMean N g β w) a ≤
    cubeSum n (siteCost N g β w) a := by
  have hs (x y) : spread N g β w x y = spread N g β w y x := by
    rw [spread,spread,oneBody_symm,add_comm]
  have he := sum_le_sum (s := univ) fun j _ => edge_sides hs (spread_pos _ _ _ _) hl a j
  rw [← mul_sum,sum_comm (s := (univ : Finset Axis)) (t := cube L n)] at he
  simp only [cubeSum,siteCost,sum_add_distrib,← sum_div,← mul_sum]
  simp only [sum_add_distrib] at he
  unfold edgeSum
  linarith only [he]

theorem thermal_cube_mass (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, boxMass (cube L n) (moved (halfCol g β w m) a) =
      total (extH N g w) β * cubeSum n (occupationMean N g β w) a := by
  simp only [boxMass,moved_sum]
  simp only [localN,moved_pop]
  simp only [pop,sum_mul,cubeSum,occupationMean,
    oneBody,number,meanOp_diag,mul_sum,testAvg_eq]
  rw [sum_comm (s := cube L n)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem thermal_cube_pairs (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, boxPairs (cube L n) (moved (halfCol g β w m) a) =
      total (extH N g w) β * cubeSum n (contactMean N g β w) a := by
  simp only [boxPairs,moved_sum]
  simp only [localPairs,moved_pop]
  simp only [pop,sum_mul,cubeSum,
    contactMean,mul_sum,testAvg_eq]
  rw [sum_comm (s := cube L n)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem moved_total (N : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, mass (moved (halfCol g β w m) a) = total (extH N g w) β := by
  rw [← halfCol_mass]
  exact sum_congr rfl fun m _ =>
    Equiv.sum_comp (Equiv.addRight (fun _ : Fin N => a)) (fun X => halfCol g β w m X ^ 2)

theorem sharp_tangent {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26)
    {k : ℕ} (hl : 2^k ≤ L+3) (f : Field L N) (r : ℝ) :
    g * ((999999/1000000) * (2*r*boxMass (cube L (2^k)) f - r^2*mass f) -
        boxMass (cube L (2^k)) f) ≤
    ((2^k:ℕ):ℝ)^3 * (g * boxPairs (cube L (2^k)) f + secondForm (boxLap L (2^k)) f) := by
  have hp : 0 < 3/2 * g := by positivity
  have hq := quad_dyadic_wide N hp (by linarith) k hl f
  have hc : (999999:ℝ)/1000000 ≤ dyadCoeff (2^k) (3/2 * g) := by
    linarith only [hg',(dyadCoeff_bounds hp (by positivity : 0 < (2:ℕ)^k)).1]
  have hn : 0 ≤ secondCount (2^k) f := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht : 2*r * boxMass (cube L (2^k)) f - r^2 * mass f ≤ secondCount (2^k) f := by
    simp only [boxMass,mass,secondCount,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun X _ => ?_
    linarith only [mul_nonneg (sq_nonneg (localN (cube L (2^k)) X-r)) (sq_nonneg (f X))]
  unfold cubicCost at hq
  have he := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 999999/1000000 by norm_num)).trans
      (mul_le_mul_of_nonneg_right hc hn)) hg.le
  linarith only [he,hq]

end BH

end

/-!
## Small-cube maximum principle and contraction of local density estimates
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem cube_lap (n : ℕ) (f : Landscape L) (a : Site L) :
    ∑ x ∈ cube L n, (lap L *ᵥ f) (x+a) = (lap L *ᵥ cubeSum n f) a := by
  simp only [lap_vec,sum_sub_distrib, ← mul_sum,cubeSum]
  rw [sum_comm (s := cube L n)]
  simp only [sum_add_distrib,add_assoc,add_sub_assoc]

theorem lap_at_maximum {f : Landscape L} {a : Site L} (hm : ∀ x, f x ≤ f a) :
    0 ≤ (lap L *ᵥ f) a := by
  rw [lap_vec,sub_nonneg]
  apply (sum_le_sum fun j _ => add_le_add (hm (a+step L j)) (hm (a-step L j))).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem local_maximum {n : ℕ} (hl : n ≤ L+3) {f d : Landscape L}
    {u v : ℝ} (hd : ∀ x, (lap L *ᵥ f) x/2 + d x ≤ u*f x + v)
    {a : Site L} (hm : ∀ x, cubeSum n f x ≤ cubeSum n f a) :
    cubeSum n d a ≤ u*cubeSum n f a + n^3*v := by
  have hh := sum_le_sum (s := cube L n) fun x _ => hd (x+a)
  rw [sum_add_distrib,← sum_div,cube_lap,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    cube_card hl,Nat.cast_pow] at hh
  exact (le_add_of_nonneg_left (div_nonneg (lap_at_maximum hm) (by norm_num))).trans hh

theorem cap_arithmetic {m g ρ X C M : ℝ}
    (hg : 0 < g) (hp : 0 < ρ) (hm : 0 < m) (hM : 0 ≤ M)
    (hh : 580 ≤ m*ρ) (hx : 0 ≤ X)
    (hl : g * (999999/1000000 * (2*(m*ρ)*X - (m*ρ)^2) - X) ≤ m*C)
    (hu : C ≤ 1003/1000 * (g*ρ)*X + m*(g*ρ/10^7 * (ρ+M))) :
    X ≤ (10048/10000*ρ + M/10^6) * m := by
  apply le_of_mul_le_mul_left _ (mul_pos hm (mul_pos hg hp))
  have ht := mul_le_mul_of_nonneg_right hh (mul_nonneg hg.le hx)
  linarith only [hl,mul_le_mul_of_nonneg_left hu hm.le,ht,
    show 0 ≤ g*m^2*ρ^2 by positivity,show 0 ≤ g*m^2*ρ*M by positivity]


theorem density_arithmetic {ρ M Y : ℝ} (hp : 0 < ρ) (hM : 0 ≤ M)
    (h : Y ≤ 10048/10000 * ρ + M/10^6 + (3/8)*(1000/400^2)*Y +
      (2/1000) * (1003/1000 * Y + (ρ+M)/10^7)) :
    Y ≤ 10095/10000 * ρ + M/10^5 := by
  linarith only [hp,hM,h]


end BH

end
