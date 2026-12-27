module

public import BH.ChoicesOfPaths
public import BH.Sectors

/-!
# Repulsive path weights, mesh limits and marked observations
-/

@[expose] public section
noncomputable section

/-!
## Finite product approximation for sub-Markov semigroups
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {ι : Type} [Fintype ι]

structure Subkernel (A : SqR ι) : Prop where
  pos : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ 1

theorem Subkernel.mul {A D : SqR ι} (hA : Subkernel A) (hD : Subkernel D) : Subkernel (A*D) where
  pos i j := sum_nonneg fun k _ => mul_nonneg (hA.pos i k) (hD.pos k j)
  row i := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (sum_le_sum fun k _ => mul_le_of_le_one_right (hA.pos i k) (hD.row k)).trans (hA.row i)

theorem Subkernel.left {A D : SqR ι} (hA : Subkernel A)
    {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i j, |D i j| ≤ a) (i j : ι) : |(A*D) i j| ≤ a := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_of_le_one_left ha (hA.row i))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_of_nonneg (hA.pos i k)]
  exact mul_le_mul_of_nonneg_left (hD k j) (hA.pos i k)

theorem Subkernel.right {A D : SqR ι} (hA : Subkernel Aᵀ)
    {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i j, |D i j| ≤ a) (i j : ι) : |(D*A) i j| ≤ a := by
  change |(D*A)ᵀ j i| ≤ a
  rw [transpose_mul]
  exact hA.left ha (fun k l => hD l k) j i

variable [DecidableEq ι]

theorem subkernel_one (ι : Type) [Fintype ι] [DecidableEq ι] : Subkernel (1 : SqR ι) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  intro i
  simp [Matrix.one_apply]

theorem Subkernel.pow {A : SqR ι} (ha : Subkernel A) (n : ℕ) : Subkernel (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact subkernel_one _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem subkernel_diff {A D : SqR ι} (ha : Subkernel A) (hd : Subkernel Dᵀ)
    {a : ℝ} (hp : 0 ≤ a) (he : ∀ i j, |A i j - D i j| ≤ a) (n : ℕ) (i j : ι) :
    |(A^n) i j - (D^n) i j| ≤ n*a := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have hu : A^(n+1)-D^(n+1) = A^n*(A-D)+(A^n-D^n)*D := by
      rw [pow_succ,pow_succ,Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [← Matrix.sub_apply,hu,Matrix.add_apply,Nat.cast_succ,add_mul,one_mul,add_comm _ a]
    exact (abs_add_le _ _).trans (add_le_add
      ((ha.pow n).left hp he i j) (hd.right (by positivity) ih i j))

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tangent_mesh {f g : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g u 0) (he : f 0 = g 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n:ℝ) * (f (t/n) - g (t/n))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => t / n) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_pos ht (Nat.cast_pos.mpr hn)).ne'
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp (hf.fun_sub hg)).comp hn
  simp only [Function.comp_def,smul_eq_mul,zero_add,he,sub_self,sub_zero] at hh
  have hk := hh.const_mul t
  simpa only [mul_zero,inv_div,← mul_assoc,mul_div_cancel₀ _ ht.ne'] using hk

theorem thermal_pow {A : SqR ι} (ha : Aᵀ = A) (t : ℝ) (n : ℕ) :
    thermal A t ^ n = thermal A (n*t) := by
  induction n with
  | zero => simp [evolution_zero]
  | succ n ih => rw [pow_succ,ih,← thermal_add ha,Nat.cast_succ,add_mul,one_mul]

theorem tangent_limit {A : ℝ → SqR ι} {D : SqR ι}
    (ha : ∀ t, 0 ≤ t → Subkernel (A t)) (hi : A 0 = 1) (hd : Dᵀ = D)
    (he : ∀ t, 0 ≤ t → Subkernel (thermal D t)ᵀ)
    (h : MatrixDeriv A (-D) 0) {t : ℝ} (ht : 0 < t) (i j : ι) :
    Tendsto (fun n : ℕ => (A (t/n)^n) i j) atTop (𝓝 (thermal D t i j)) := by
  have hf := thermal_left hd 0
  rw [evolution_zero,Matrix.mul_one] at hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ n : ℕ in atTop, ∀ k l, |(n:ℝ) * (A (t/n) k l - thermal D (t/n) k l)| < ε/2 := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    have hl := (tangent_mesh (h k l) (hf k l) (by rw [hi,evolution_zero]) ht).abs
    rw [abs_zero] at hl
    exact hl.eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hu k l : |A (t/n) k l - thermal D (t/n) k l| ≤ ε/2/n := by
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    exact (hn k l).le
  have hc := subkernel_diff (ha (t/n) (by positivity)) (he _ (by positivity))
    (by positivity) hu n i j
  rw [thermal_pow hd,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hc
  rw [Real.dist_eq]
  exact hc.trans_lt (half_lt_self hε)

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem thermal_kill {A : SqR ι} (ha : Aᵀ = A)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) (hs : ∀ i, 0 ≤ ∑ j, A i j)
    {t : ℝ} (ht : 0 ≤ t) : Subkernel (thermal A t) where
  pos := thermal_nonneg ho ht
  row i := by
    let f := fun s => ∑ j, thermal A s i j
    let d := fun s => ∑ j, (-(thermal A s * A)) i j
    have hd (s) : HasDerivAt f (d s) s :=
      HasDerivAt.fun_sum fun j _ => thermal_right ha s i j
    have hh : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt) ?_
      intro s h
      have hp := interior_subset h
      unfold d
      simp only [Matrix.neg_apply,sum_neg_distrib,Matrix.mul_apply,neg_nonpos]
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_nonneg fun k _ => mul_nonneg (thermal_nonneg ho hp i k) (hs k)
    simpa [f,evolution_zero,Matrix.one_apply] using hh (Set.self_mem_Ici) ht ht

end

end BH

end


namespace BH
def sectorZ (L N : ℕ) (g β : ℝ) := total (extH N g (0 : Landscape L)) β
def bare (L N : ℕ) (g β : ℝ) := thermal (extH N g (0 : Landscape L)) β
end BH

/-!
## Lie product limit of independent random walks with the on-site contact
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def pathGen (L N : ℕ) (g : ℝ) := externalRaw N g (0 : Landscape L)

def paths (L N : ℕ) (g t : ℝ) := thermal (pathGen L N g) t

theorem pathGen_symm (L N : ℕ) (g : ℝ) : (pathGen L N g)ᵀ = pathGen L N g := by
  rw [pathGen,externalRaw,transpose_sub,diagonal_transpose,tier_transpose]
  rw [show (neighbors L)ᵀ = neighbors L from Matrix.ext fun x y => neighbors_symm y x]

theorem pathGen_off (g : ℝ) (X Y : Labels L N) (h : X ≠ Y) :
    pathGen L N g X Y ≤ 0 := by
  rw [pathGen,externalRaw,Matrix.sub_apply,diagonal_apply_ne _ h,zero_sub,neg_nonpos,
    tier,Matrix.sum_apply]
  exact sum_nonneg fun i _ => by rw [slot_entry]; split; exact neighbors_nonneg _ _; exact le_rfl

theorem pathGen_total (g : ℝ) (X : Labels L N) :
    ∑ Y, pathGen L N g X Y = g*pairs (pack X) := by
  have hx : (pathGen L N g *ᵥ (fun _ => 1)) X = g*pairs (pack X) := by
    rw [pathGen,externalRaw,sub_mulVec,Pi.sub_apply,mulVec_diagonal,jump_tier]
    simp [onsite,jump,Axis]
    ring
  simpa [mulVec,dotProduct] using hx

theorem paths_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Subkernel (paths L N g t) :=
  thermal_kill (pathGen_symm L N g) (pathGen_off g)
    (fun X => by rw [pathGen_total]; exact mul_nonneg hg (pairs_nonneg _)) ht

theorem paths_symm (L N : ℕ) (g t : ℝ) : (paths L N g t)ᵀ = paths L N g t :=
  thermal_symm (pathGen_symm _ _ _) t

theorem paths_acts (L N : ℕ) (g t : ℝ) : Acts (paths L N g t) (bare L N g t) :=
  evolution_intertwine (pathGen_symm _ _ _) (ext_symm _ _ _) (B L N)
    (external_acts N g _) t

theorem pathGen_tier (L N : ℕ) (g : ℝ) :
    pathGen L N g = diagonal (fun X => g*pairs (pack X)) + tier N (lap L) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let f : Field L N := Pi.single i 1
  funext X
  change (pathGen L N g *ᵥ f) X = _
  rw [pathGen,externalRaw,sub_mulVec,add_mulVec,Pi.sub_apply,Pi.add_apply,mulVec_diagonal,
    mulVec_diagonal,tier_vec,tier_vec]
  simp only [lap,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    sub_mul,sum_sub_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,onsite,Pi.zero_apply,
    sum_const_zero,sum_ite_eq,mem_univ,ite_true,Function.update_eq_self,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold f
  ring

def micro (L N : ℕ) (g t : ℝ) : Raw L N :=
  Matrix.of fun X Y => weight (g*(pairs (pack X)+pairs (pack Y))/2) t * liftAll N (walk L t) X Y

theorem micro_symm (L N : ℕ) (g t : ℝ) : (micro L N g t)ᵀ = micro L N g t := by
  ext X Y
  rw [transpose_apply,micro,of_apply,of_apply,add_comm (pairs (pack Y))]
  congr 1
  simp only [liftAll,tens,of_apply]
  exact prod_congr rfl fun i _ => walk_symm t (Y i) (X i)

theorem micro_zero (L N : ℕ) (g : ℝ) : micro L N g 0 = 1 := by
  ext X Y
  simp only [micro,of_apply,weight,neg_zero,zero_mul,Real.exp_zero,one_mul,walk_zero]
  exact congrArg (fun A : Raw L N => A X Y) (tens_one _ _)

theorem free_row (N : ℕ) (t : ℝ) (X : Labels L N) : ∑ Y, liftAll N (walk L t) X Y = 1 := by
  simp only [liftAll,tens,of_apply]
  simpa only [walk_row,prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : Fin N => Site L) (fun i y => walk L t (X i) y)).symm

theorem lift_walk_nonneg {t : ℝ} (ht : 0 ≤ t) (X Y : Labels L N) :
    0 ≤ liftAll N (walk L t) X Y := by
  simp only [liftAll,tens,of_apply]
  exact prod_nonneg fun _ _ => walk_nonneg ht _ _

theorem micro_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Subkernel (micro L N g t) where
  pos X Y := mul_nonneg (weight_pos _ _).le (lift_walk_nonneg ht X Y)
  row X := by
    rw [← free_row N t X]
    apply sum_le_sum
    intro Y _
    rw [micro,of_apply]
    apply mul_le_of_le_one_left (lift_walk_nonneg ht X Y)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (div_nonneg (mul_nonneg hg (add_nonneg (pairs_nonneg _) (pairs_nonneg _))) (by norm_num)))

theorem lift_deriv_zero (L N : ℕ) :
    MatrixDeriv (fun t => liftAll N (walk L t)) (-(tier N (lap L))) 0 := by
  intro X Y
  have ht := walk_deriv L 0
  rw [walk_zero,Matrix.one_mul] at ht
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun i : Fin N => fun t => walk L t (X i) (Y i))
    (fun i _ => ht (X i) (Y i))
  simp only [smul_eq_mul,walk_zero,Matrix.neg_apply,mul_neg,sum_neg_distrib] at hd
  simp only [liftAll,tens,of_apply]
  convert hd using 1
  rw [Matrix.neg_apply,tier,Matrix.sum_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [slot,tens,of_apply,← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

theorem micro_deriv (L N : ℕ) (g : ℝ) :
    MatrixDeriv (micro L N g) (-(pathGen L N g)) 0 := by
  intro X Y
  have ht := (weight_deriv (g*(pairs (pack X)+pairs (pack Y))/2) 0).mul
    (lift_deriv_zero L N X Y)
  simp only [walk_zero,show liftAll N (1 : Orb L) = 1 from tens_one _ _] at ht
  rw [pathGen_tier,Matrix.neg_apply,Matrix.add_apply]
  simp only [micro,of_apply]
  convert ht using 1
  simp only [weight,neg_zero,zero_mul,Real.exp_zero,Matrix.neg_apply,Matrix.one_apply,
    diagonal_apply]
  split_ifs with he
  · subst Y
    ring
  ring

def mesh (L N : ℕ) (g t : ℝ) (n : ℕ) := micro L N g (t/n) ^ n

theorem mesh_limit {g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t) (X Y : Labels L N) :
    Tendsto (fun n => mesh L N g t n X Y) atTop (𝓝 (paths L N g t X Y)) :=
  tangent_limit (fun _ hr => micro_sub hg hr) (micro_zero L N g) (pathGen_symm _ _ _)
    (fun _ hr => by rw [thermal_symm (pathGen_symm _ _ _)]; exact paths_sub hg hr)
    (micro_deriv L N g) ht X Y

theorem mesh_symm (L N : ℕ) (g t : ℝ) (n : ℕ) : (mesh L N g t n)ᵀ = mesh L N g t n := by
  rw [mesh,transpose_pow,micro_symm]

theorem mesh_sub {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    Subkernel (mesh L N g t n) :=
  (micro_sub hg (div_nonneg ht (Nat.cast_nonneg _))).pow n

theorem mesh_zero (L N : ℕ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    mesh L N 0 t n = liftAll N (walk L t) := by
  have hm (r : ℝ) : micro L N 0 r = liftAll N (walk L r) := by
    ext X Y
    simp [micro,weight]
  have hh (r : ℝ) (k : ℕ) : liftAll N (walk L r) ^ k = liftAll N (walk L (k*r)) := by
    induction k with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul,walk_zero]
      exact (tens_one _ _).symm
    | succ k ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,walk_add]
      exact tens_mul _ _
  rw [mesh,hm,hh,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem paths_free {t : ℝ} (ht : 0 < t) (N : ℕ) :
    paths L N 0 t = liftAll N (walk L t) := by
  ext X Y
  apply tendsto_nhds_unique (mesh_limit le_rfl ht X Y)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mesh_zero L N t hn]

end BH

end

/-!
## Finite trajectory ensembles with pairwise repulsion
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- A finite ensemble of single-particle trajectories with pairwise killing. -/
structure Segment (L : ℕ) (Ω : Type) where
  src : Ω → Site L
  dst : Ω → Site L
  w : Ω → ℝ
  cost : Ω → Ω → ℝ
  nonneg : ∀ a, 0 ≤ w a
  repels : ∀ a b, 0 ≤ cost a b

variable {Ω T : Type}
abbrev Family (Ω : Type) (N : ℕ) := Fin N → Ω

def pairSum (c : Ω → Ω → ℝ) (a : Family Ω N) :=
  (∑ i, ∑ j, if i = j then 0 else c (a i) (a j))/2

theorem pairSum_nn {c : Ω → Ω → ℝ} (hc : ∀ a b, 0 ≤ c a b) (a : Family Ω N) :
    0 ≤ pairSum c a :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact le_rfl; exact hc _ _)
    (by norm_num)

theorem pairSum_add (c d : Ω → Ω → ℝ) (a : Family Ω N) :
    pairSum (fun x y => c x y + d x y) a = pairSum c a + pairSum d a := by
  simp only [pairSum,ite_zero_add, sum_add_distrib,add_div]

namespace Segment

variable (S : Segment L Ω)

def value (a : Family Ω N) := (∏ i, S.w (a i)) * Real.exp (-pairSum S.cost a)

theorem value_nn (a : Family Ω N) : 0 ≤ S.value a :=
  mul_nonneg (prod_nonneg fun _ _ => S.nonneg _) (Real.exp_pos _).le

def start (a : Family Ω N) : Labels L N := S.src ∘ a
def finish (a : Family Ω N) : Labels L N := S.dst ∘ a

def fixed (a : Family Ω N) (X Y : Labels L N) :=
  if X = S.start a ∧ Y = S.finish a then S.value a else 0

theorem fixed_nn (a : Family Ω N) (X Y : Labels L N) : 0 ≤ S.fixed a X Y := by
  rw [fixed]
  split
  · exact S.value_nn a
  · exact le_rfl

def trialPath (f : Ω → ℝ) (x y : Site L) (a : Ω) : ℝ :=
  if x = S.src a ∧ y = S.dst a then f a * S.w a else 0

variable [Fintype Ω]

def matrix (N : ℕ) : Raw L N := Matrix.of fun X Y => ∑ a, S.fixed a X Y
def single (f : Ω → ℝ) : Orb L := Matrix.of fun x y => ∑ a, S.trialPath f x y a

theorem matrix_nn (X Y : Labels L N) : 0 ≤ S.matrix N X Y := by
  rw [matrix,of_apply]
  exact sum_nonneg fun a _ => S.fixed_nn a X Y

theorem single_nn {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (x y : Site L) :
    0 ≤ S.single f x y := by
  rw [single,of_apply]
  apply sum_nonneg
  intro a _
  rw [trialPath]
  split
  · exact mul_nonneg (hf a) (S.nonneg a)
  · exact le_rfl

end Segment

namespace Segment

variable (S : Segment L Ω) (D : Segment L T)

def link : Segment L (Ω × T) where
  src z := S.src z.1
  dst z := D.dst z.2
  w z := if S.dst z.1 = D.src z.2 then S.w z.1 * D.w z.2 else 0
  cost z z' := S.cost z.1 z'.1 + D.cost z.2 z'.2
  nonneg _ := by split; exact mul_nonneg (S.nonneg _) (D.nonneg _); exact le_rfl
  repels _ _ := add_nonneg (S.repels _ _) (D.repels _ _)

theorem link_value (a : Family Ω N) (b : Family T N) :
    (S.link D).value (fun i => (a i,b i)) =
      if S.finish a = D.start b then S.value a * D.value b else 0 := by
  have h : pairSum (S.link D).cost (fun i => (a i,b i)) =
      pairSum S.cost a + pairSum D.cost b :=
    pairSum_add (Ω := Ω × T) (fun z z' => S.cost z.1 z'.1) (fun z z' => D.cost z.2 z'.2) (fun i => (a i,b i))
  rw [value,h]
  simp only [link,prod_ite_zero,mem_univ,forall_const,prod_mul_distrib,ite_mul,zero_mul,
    finish,start,Function.comp_def,funext_iff,neg_add,Real.exp_add,value]
  split <;> ring

theorem link_fixed (a : Family Ω N) (b : Family T N) (X Y : Labels L N) :
    (S.link D).fixed (fun i => (a i,b i)) X Y =
      ∑ Z, S.fixed a X Z * D.fixed b Z Y := by
  rw [fixed,link_value]
  have he z : S.fixed a X z * D.fixed b z Y =
      if z = S.finish a then
       (if X = S.start a ∧ Y = D.finish b then
         (if S.finish a = D.start b then S.value a * D.value b else 0)
        else 0) else 0 := by
    rw [fixed,fixed]
    by_cases h : z = S.finish a
    · subst z; split_ifs <;> simp_all
    · simp [h]
  simp only [he,sum_ite_eq',mem_univ,ite_true]
  rfl

variable [Fintype Ω] [Fintype T]

theorem link_matrix (N : ℕ) :
    (S.link D).matrix N = S.matrix N * D.matrix N := by
  ext X Y
  rw [matrix,Matrix.of_apply,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Ω) (fun _ => T)).symm,
    Fintype.sum_prod_type]
  change (∑ a : Family Ω N, ∑ b : Family T N, (S.link D).fixed
    (fun i => (a i,b i)) X Y) = _
  simp only [link_fixed,Matrix.mul_apply,matrix,of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Family Ω N))) (t := (univ : Finset (Labels L N)))]
  rw [sum_comm (s := (univ : Finset (Family T N))) (t := (univ : Finset (Labels L N)))]

end Segment

namespace Segment

variable (S : Segment L Ω) (D : Segment L T)

theorem link_trial (f : Ω → ℝ) (u : T → ℝ) (x y : Site L) (a : Ω) (b : T) :
    (S.link D).trialPath (fun z => f z.1 * u z.2) x y (a,b) =
      ∑ z, S.trialPath f x z a * D.trialPath u z y b := by
  have he z : S.trialPath f x z a * D.trialPath u z y b =
      if z = S.dst a then (S.link D).trialPath (fun z => f z.1 * u z.2) x y (a,b) else 0 := by
    by_cases h : z = S.dst a
    · subst z
      simp only [trialPath,link,and_true,ite_true]
      by_cases h₁ : x = S.src a
      · by_cases h₂ : y = D.dst b
        · by_cases h₃ : S.dst a = D.src b <;> simp [h₁,h₂,h₃]
          ring
        · simp [h₂]
      · simp [h₁]
    simp [trialPath,h]
  simp only [he,sum_ite_eq',mem_univ,ite_true]

variable [Fintype Ω] [Fintype T]

theorem link_single (f : Ω → ℝ) (u : T → ℝ) :
    (S.link D).single (fun z => f z.1 * u z.2) = S.single f * D.single u := by
  ext x y
  simp only [single,of_apply,Fintype.sum_prod_type,link_trial,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset (Site L)))]
  rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset (Site L)))]

theorem link_single_free :
    (S.link D).single (fun _ => 1) = S.single (fun _ => 1) * D.single (fun _ => 1) := by
  simpa using S.link_single D (fun _ => 1) (fun _ => 1)

end Segment

end BH

end

/-!
## A finite representation on every equally spaced time partition
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def tickHits (z z' : Site L × Site L) :=
  sameSite z.1 z'.1 + sameSite z.2 z'.2

theorem pair_tickHits (X Y : Labels L N) (α : ℝ) :
    pairSum (fun z z' => α * tickHits z z') (fun i => (X i,Y i)) =
      α*(pairs (pack X)+pairs (pack Y)) := by
  have hh : (∑ i, ∑ j, if i=j then (0:ℝ) else α * tickHits (X i,Y i) (X j,Y j)) =
      α * ((∑ i, partners X i (X i)) + ∑ i, partners Y i (Y i)) := by
    simp only [partners,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i=j <;> simp [h,tickHits]
  simp only [pairSum,hh,partners_sum]
  ring

def tick (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) : Segment L (Site L × Site L) where
  src z := z.1
  dst z := z.2
  w z := walk L t z.1 z.2
  cost z z' := (g*t/2) * tickHits z z'
  nonneg _ := walk_nonneg ht _ _
  repels _ _ := by
    apply mul_nonneg (by positivity)
    unfold tickHits sameSite
    split_ifs <;> norm_num

variable {g t : ℝ}

theorem tick_family (hg : 0 ≤ g) (ht : 0 ≤ t) (X Y : Labels L N) :
    (tick L hg ht).value (fun i => (X i,Y i)) = micro L N g t X Y := by
  rw [Segment.value,micro,of_apply,weight]
  change _ * Real.exp (-pairSum (fun z z' => g*t/2 * tickHits z z') (fun i => (X i,Y i))) = _
  rw [pair_tickHits,mul_comm,show -(g*t/2 * (pairs (pack X)+pairs (pack Y))) =
    -t*(g*(pairs (pack X)+pairs (pack Y))/2) by ring]
  rfl

theorem tick_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    (tick L hg ht).matrix N = micro L N g t := by
  ext X Y
  rw [Segment.matrix,of_apply,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow
    (Fin N) (fun _ => Site L) (fun _ => Site L)).symm,Fintype.sum_prod_type]
  change (∑ A : Labels L N, ∑ D : Labels L N, if X = A ∧ Y = D then
    (tick L hg ht).value (fun i => (A i,D i)) else 0) = _
  simp [ite_and,tick_family]

theorem tick_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    (tick L hg ht).single (fun _ => 1) = walk L t := by
  ext x y
  simp [Segment.single,Fintype.sum_prod_type,Segment.trialPath,tick,ite_and]

def still (L : ℕ) : Segment L (Site L) where
  src := id
  dst := id
  w _ := 1
  cost _ _ := 0
  nonneg _ := zero_le_one
  repels _ _ := le_rfl

theorem still_matrix (L N : ℕ) : (still L).matrix N = 1 := by
  ext X Y
  simp [Segment.matrix,Segment.fixed,Segment.start,Segment.finish,Segment.value,pairSum,
    still,ite_and,Matrix.one_apply,eq_comm]

theorem still_single (L : ℕ) : (still L).single (fun _ => 1) = 1 := by
  ext x y
  simp [Segment.single,Segment.trialPath,still,ite_and,Matrix.one_apply,eq_comm]

def Film (L : ℕ) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) (Site L) (fun _ A => (Site L × Site L) × A)

instance filmFinite (L : ℕ) : ∀ n, Fintype (Film L n) :=
  Nat.rec (motive := fun n => Fintype (Film L n))
    (inferInstanceAs (Fintype (Site L)))
    (fun n h => @instFintypeProd (Site L × Site L) (Film L n) _ h)

def slice (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) : (n : ℕ) → Segment L (Film L n) :=
  Nat.rec (motive := fun n => Segment L (Film L n)) (still L)
    (fun _ prev => (tick L hg ht).link prev)

theorem slice_zero (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) : slice L hg ht 0 = still L := rfl

theorem slice_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (slice L hg ht n).matrix N = micro L N g t ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact still_matrix L N
  | succ n ih =>
    change ((tick L hg ht).link (slice L hg ht n)).matrix N = _
    rw [Segment.link_matrix,tick_matrix,ih,pow_succ']

theorem slice_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (slice L hg ht n).single (fun _ => 1) = walk L (n*t) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,walk_zero]
    exact still_single L
  | succ n ih =>
    change ((tick L hg ht).link (slice L hg ht n)).single (fun _ => 1) = _
    rw [Segment.link_single_free,tick_single,ih,← walk_add,Nat.cast_succ,add_mul,one_mul,add_comm t]

def runFilm (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :=
  slice L hg (div_nonneg ht (Nat.cast_nonneg (α := ℝ) n)) n

theorem runFilm_matrix (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) :
    (runFilm L hg ht n).matrix N = mesh L N g t n :=
  slice_matrix _ _ _ _ _

theorem runFilm_single (L : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (runFilm L hg ht n).single (fun _ => 1) = walk L t := by
  rw [runFilm,slice_single,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end BH

end

/-!
## Trajectory observables and the contact measure on a time mesh
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

namespace Segment

variable {Ω T : Type} (S : Segment L Ω) (D : Segment L T)
  [Fintype Ω] [Fintype T]

def measure (N : ℕ) : (Family Ω N → ℝ) →ₗ[ℝ] Raw L N where
  toFun F := Matrix.of fun X Y => ∑ a, F a * S.fixed a X Y
  map_add' F G := by
    ext X Y
    simp [add_mul,sum_add_distrib]
  map_smul' c F := by
    ext X Y
    simp [mul_assoc,mul_sum]

theorem measure_apply (F : Family Ω N → ℝ) (X Y : Labels L N) :
    S.measure N F X Y = ∑ a, F a * S.fixed a X Y := rfl

theorem measure_base (N : ℕ) : S.measure N (fun _ => 1) = S.matrix N := by
  ext X Y
  simp [measure_apply,matrix]

theorem measure_start (f : Field L N) :
    S.measure N (fun a => f (S.start a)) = diagonal f * S.matrix N := by
  ext X Y
  rw [measure_apply,diagonal_mul,matrix,of_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [fixed]
  split_ifs with h
  · rw [h.1]
  · simp

theorem measure_finish (f : Field L N) :
    S.measure N (fun a => f (S.finish a)) = S.matrix N * diagonal f := by
  ext X Y
  rw [measure_apply,mul_diagonal,matrix,of_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [fixed]
  split_ifs with h
  · rw [h.2,mul_comm]
  · simp

theorem measure_link (F : Family Ω N → ℝ) (G : Family T N → ℝ) :
    (S.link D).measure N (fun a => F (Prod.fst ∘ a) * G (Prod.snd ∘ a)) =
      S.measure N F * D.measure N G := by
  ext X Y
  rw [measure_apply,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow
    (Fin N) (fun _ => Ω) (fun _ => T)).symm,Fintype.sum_prod_type]
  change (∑ a : Family Ω N, ∑ b : Family T N,
    F a * G b * (S.link D).fixed (fun i => (a i,b i)) X Y) = _
  simp only [link_fixed,Matrix.mul_apply,measure_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Family Ω N))) (t := (univ : Finset (Labels L N)))]
  rw [sum_comm (s := (univ : Finset (Family T N))) (t := (univ : Finset (Labels L N)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem measure_first (F : Family Ω N → ℝ) :
    (S.link D).measure N (fun a => F (Prod.fst ∘ a)) =
      S.measure N F * D.matrix N := by
  simpa only [mul_one,measure_base] using S.measure_link D F (fun _ => 1)

theorem measure_second (G : Family T N → ℝ) :
    (S.link D).measure N (fun a => G (Prod.snd ∘ a)) =
      S.matrix N * D.measure N G := by
  simpa only [one_mul,measure_base] using S.measure_link D (fun _ => 1) G

end Segment

def tickAt (L : ℕ) {n : ℕ} : Fin n → Film L n → (Site L × Site L) :=
  Nat.rec (motive := fun m => Fin m → Film L m → (Site L × Site L))
    (fun i => Fin.elim0 i)
    (fun m prev i => Fin.cases (motive := fun _ => Film L (m+1) → Site L × Site L)
      (fun z => Prod.fst z) (fun j z => prev j (Prod.snd z)) i) n

abbrev MomentPair (n : ℕ) := Fin n × Bool

def readAt {n : ℕ} (L : ℕ) (i : MomentPair n) (a : Film L n) : Site L :=
  if i.2 then (tickAt L i.1 a).2 else (tickAt L i.1 a).1

def instant {n : ℕ} (i : MomentPair n) : ℕ := i.1.val + if i.2 then 1 else 0

theorem instant_le {n : ℕ} (i : MomentPair n) : instant i ≤ n := by
  rw [instant]
  split <;> omega

theorem fee_tick {n : ℕ} (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (a b : Film L n) :
    (slice L hg ht n).cost a b =
      ∑ i : Fin n, g*t/2 * tickHits (tickAt L i a) (tickAt L i b) := by
  induction n with
  | zero => simp [slice_zero,still]
  | succ n ih =>
    change g*t/2 * tickHits (Prod.fst a) (Prod.fst b) +
      (slice L hg ht n).cost (Prod.snd a) (Prod.snd b) = _
    rw [ih,Fin.sum_univ_succ]
    rfl

theorem fee_sum {n : ℕ} (L : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (a b : Film L n) :
    (slice L hg ht n).cost a b =
      ∑ i : MomentPair n, g*t/2 * sameSite (readAt L i a) (readAt L i b) := by
  rw [fee_tick,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [readAt,tickHits,mul_add,add_comm]

end BH

end

/-!
## Integrable three-dimensional return kernels on the discrete time grid
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

def transient (v : ℝ) := 1/((1+v)*Real.sqrt (1+v))

theorem transient_pos {v : ℝ} (hv : 0 ≤ v) : 0 < transient v := by
  unfold transient
  positivity

theorem transient_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : transient v ≤ transient u := by
  have hh : 1+u ≤ 1+v := by linarith
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hh (Real.sqrt_le_sqrt hh)
    (Real.sqrt_nonneg _) (by linarith))

theorem transient_double {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    transient v ≤ 3*transient (u+v) := by
  have h₁ : 1+(u+v) ≤ 2*(1+v) := by linarith
  have h₂ : Real.sqrt (1+(u+v)) ≤ 3/2 * Real.sqrt (1+v) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith)]
    constructor
    · positivity
    · linarith
  have hs := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by linarith)
  rw [transient,transient]
  have h₀ : 0 ≤ v := hu.trans hv
  field_simp
  linarith only [hs]

theorem transient_piece {δ v : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) :
    δ * transient v ≤ 3 * (1/Real.sqrt (1+v) - 1/Real.sqrt (1+(v+δ))) := by
  let a := Real.sqrt (1+v)
  let b := Real.sqrt (1+(v+δ))
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : a^2 = 1+v := Real.sq_sqrt (by positivity)
  have hf : b^2 = 1+(v+δ) := Real.sq_sqrt (by positivity)
  have hx : b ≤ 6/5*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he,hf]
    linarith
  have hh : (b+a)*b ≤ 3*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right hx hb.le,mul_le_mul_of_nonneg_right hx ha.le,
      sq_nonneg a]
  change δ*(1/((1+v)*a)) ≤ 3*(1/a-1/b)
  rw [← he]
  field_simp
  have hy : (b-a)*(b+a) = δ := by linarith only [he,hf]
  have hz : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz),
    congrArg (fun x => x*b) hy]

theorem transient_grid {δ u : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (n : ℕ) :
    ∑ i : Fin n, δ * transient (u+i.val*δ) ≤ 3/Real.sqrt (1+u) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * transient (u+i*δ))]
  let f (i : ℕ) := 3/Real.sqrt (1+(u+i*δ))
  have h (i : ℕ) : δ * transient (u+i*δ) ≤ f i - f (i+1) := by
    unfold f
    rw [Nat.cast_add_one,add_mul,one_mul,← add_assoc u _ δ]
    apply (transient_piece (by positivity : 0 ≤ u+i*δ) hd hd').trans
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := range n) fun i _ => h i).trans
  rw [Finset.sum_range_sub']
  simp only [f,Nat.cast_zero,zero_mul,add_zero]
  exact sub_le_self _ (by positivity)

def early (u : ℝ) (v : ℝ) : ℝ := if v ≤ u then 1 else 0

theorem early_grid {δ u : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ) (n : ℕ) :
    ∑ i : Fin n, δ * early u (i.val*δ) ≤ u+δ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * early u (i*δ))]
  let f (i : ℕ) := min (i*δ) (u+δ)
  have h (i : ℕ) : δ * early u (i*δ) ≤ f (i+1) - f i := by
    unfold f early
    rw [Nat.cast_add_one,add_mul,one_mul]
    split_ifs with h
    · rw [min_eq_left (by linarith),min_eq_left (by linarith),mul_one]
      linarith
    · rw [mul_zero]
      exact sub_nonneg.mpr (min_le_min_right _ (by linarith))
  apply (sum_le_sum (s := range n) fun i _ => h i).trans
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (show 0 ≤ f 0 by unfold f; positivity)).trans (min_le_right _ _)

theorem mesh_quadrature {n : ℕ} (f : ℕ → ℝ) (hf : Antitone f) :
    ∑ i : MomentPair n, f (instant i) ≤ 2 * ∑ i : Fin n, f i := by
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Fintype.sum_bool,instant,ite_true,Bool.false_eq_true,ite_false,add_zero]
  linarith only [hf (Nat.le_succ i.val)]

theorem reflected_quadrature {n : ℕ} (f : ℕ → ℝ) :
    ∑ i : MomentPair n, f (n-instant i) = ∑ i : MomentPair n, f (instant i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← Equiv.sum_comp Fin.revPerm (fun i => ∑ b, f (instant (i,b)))]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,instant,ite_true,Bool.false_eq_true,ite_false,add_zero,
    Fin.revPerm_apply,Fin.val_rev]
  rw [show n-(i.val+1)+1=n-i.val by omega,add_comm]

end BH

end

/-!
## Single-time insertions at arbitrary mesh points
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

theorem single_src (f : Landscape L) :
    S.single (fun a => f (S.src a)) = diagonal f * S.single (fun _ => 1) := by
  ext x y
  rw [diagonal_mul]
  simp only [single,of_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [trialPath,trialPath]
  split_ifs with h
  · rw [h.1,one_mul]
  · simp

theorem single_dst (f : Landscape L) :
    S.single (fun a => f (S.dst a)) = S.single (fun _ => 1) * diagonal f := by
  ext x y
  rw [mul_diagonal]
  simp only [single,of_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [trialPath,trialPath]
  split_ifs with h
  · rw [h.2,one_mul,mul_comm]
  · simp

end Segment

variable {g t : ℝ} {n : ℕ}

def seen (L : ℕ) (i : MomentPair n) (a : Family (Film L n) N) : Labels L N := readAt L i ∘ a

theorem read_test (hg : 0 ≤ g) (ht : 0 ≤ t) (i : MomentPair n) (F : Field L N) :
    (slice L hg ht n).measure N (fun a => F (seen L i a)) =
      micro L N g t ^ instant i * diagonal F * micro L N g t ^ (n-instant i) := by
  induction n with
  | zero => exact Fin.elim0 i.1
  | succ n ih =>
    rcases i with ⟨i,b⟩
    cases i using Fin.cases with
    | zero =>
      cases b
      · change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
          F ((tick L hg ht).start (Prod.fst ∘ a))) =
          micro L N g t ^ 0 * diagonal F * micro L N g t ^ (n+1)
        rw [Segment.measure_first _ _ (fun a => F ((tick L hg ht).start a)),
          Segment.measure_start,tick_matrix,slice_matrix,pow_zero,Matrix.one_mul,pow_succ',
          Matrix.mul_assoc]
      · change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
          F ((tick L hg ht).finish (Prod.fst ∘ a))) =
          micro L N g t ^ 1 * diagonal F * micro L N g t ^ n
        rw [Segment.measure_first _ _ (fun a => F ((tick L hg ht).finish a)),
          Segment.measure_finish,tick_matrix,slice_matrix,pow_one]
    | succ j =>
      change ((tick L hg ht).link (slice L hg ht n)).measure N (fun a =>
        F (seen L (j,b) (Prod.snd ∘ a))) = _
      rw [Segment.measure_second _ _ (fun a => F (seen L (j,b) a)),
        tick_matrix,ih,show instant (j.succ,b) = instant (j,b)+1 from by
          simp [instant,Nat.add_right_comm],Nat.add_sub_add_right,pow_succ',
        Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem tip_read (hg : 0 ≤ g) (ht : 0 ≤ t) (i : MomentPair n) (f : Landscape L) :
    (slice L hg ht n).single (fun a => f (readAt L i a)) =
      walk L (instant i*t) * diagonal f * walk L (((n-instant i:ℕ):ℝ)*t) := by
  induction n with
  | zero => exact Fin.elim0 i.1
  | succ n ih =>
    rcases i with ⟨i,b⟩
    cases i using Fin.cases with
    | zero =>
      have he : (slice L hg ht (n+1)).single (fun a => f (readAt L (0,b) a)) =
          (tick L hg ht).single (fun z => f (if b then z.2 else z.1)) *
          (slice L hg ht n).single (fun _ => 1) := by
        rw [← Segment.link_single]
        simp only [mul_one]
        rfl
      rw [he,slice_single]
      cases b
      · have ha : (tick L hg ht).single (fun z => f z.1) = diagonal f * walk L t := by
          rw [← tick_single L hg ht]
          exact Segment.single_src _ _
        simp only [Bool.false_eq_true,ite_false,ha,instant,Fin.val_zero,add_zero,Nat.sub_zero,
          Nat.cast_zero,zero_mul,walk_zero,Nat.cast_add_one,add_mul,one_mul]
        rw [Matrix.mul_assoc,add_comm _ t,walk_add]
      · have ha : (tick L hg ht).single (fun z => f z.2) = walk L t * diagonal f := by
          rw [← tick_single L hg ht]
          exact Segment.single_dst _ _
        simp [ha,instant]
    | succ j =>
      have he : (slice L hg ht (n+1)).single (fun a => f (readAt L (j.succ,b) a)) =
          (tick L hg ht).single (fun _ => 1) *
          (slice L hg ht n).single (fun a => f (readAt L (j,b) a)) := by
        rw [← Segment.link_single]
        simp only [one_mul]
        rfl
      rw [he,tick_single,ih,show instant (j.succ,b) = instant (j,b)+1 from by
          simp [instant,Nat.add_right_comm],Nat.add_sub_add_right,Nat.cast_add_one,add_mul,
        one_mul,add_comm _ t,walk_add,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end BH

end

section
open Classical Matrix Finset Filter Topology
namespace BH
variable {L N : ℕ}
def MatLimit {ι κ : Type} (A : ℕ → Matrix ι κ ℝ) (B : Matrix ι κ ℝ) :=
  ∀ x y, Tendsto (fun n => A n x y) atTop (𝓝 (B x y))

namespace MatLimit

variable {ι κ γ : Type} {A : ℕ → Matrix ι κ ℝ} {B : Matrix ι κ ℝ}

theorem const (D : Matrix ι κ ℝ) : MatLimit (fun _ => D) D :=
  fun _ _ => tendsto_const_nhds

theorem mul [Fintype κ] (h : MatLimit A B) {C : ℕ → Matrix κ γ ℝ} {D : Matrix κ γ ℝ}
    (k : MatLimit C D) : MatLimit (fun n => A n * C n) (B*D) := by
  intro x y
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum univ fun z _ => (h x z).mul (k z y)

theorem tr [Fintype ι] {C : ℕ → SqR ι} {D : SqR ι} (h : MatLimit C D) :
    Tendsto (fun n => (C n).trace) atTop (𝓝 D.trace) := by
  simp only [Matrix.trace,diag_apply]
  exact tendsto_finsetSum univ fun i _ => h i i

theorem stamp {C : ℕ → Raw L N} {D : Raw L N} (h : MatLimit C D) :
    MatLimit (fun n => stamped (C n)) (stamped D) :=
  ((const _).mul h).mul (const _)

end MatLimit


end BH
end
