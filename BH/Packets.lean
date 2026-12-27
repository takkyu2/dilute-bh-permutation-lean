module

public import BH.Insertion

/-!
# Smooth one-body exchanges and localized energy estimates

Selected finite-volume lemmas adapted from `cubic-bose-hubbard-bec-lean`
(`BH.LocalDensity`), omitting the small-coupling scale arguments.
-/

@[expose] public section
noncomputable section

/-!
## A local density equation with a heat-kernel remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def spread (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  occupationMean N g β w x + occupationMean N g β w y - 2 * oneBody N g β w x y

theorem spread_pos (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    0 ≤ spread N g β w x y := by
  obtain ⟨ι,inst,v,hv⟩ := oneBody_gram N g β w
  simp only [spread,occupationMean,hv,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_nonneg fun k _ => by nlinarith only [sq_nonneg (v x k - v y k)]

theorem oneBody_le {g β M : ℝ} {w : Landscape L}
    (h : ∀ x, occupationMean N g β w x ≤ M) (x y : Site L) :
    oneBody N g β w x y ≤ M := by
  have hp := spread_pos N g β w x y
  unfold spread at hp
  linarith only [hp,h x,h y]

theorem diffuse_offer {g β r M : ℝ} {w : Landscape L}
    (h : ∀ x, occupationMean N g β w x ≤ M) (hr : 0 ≤ r) (x : Site L) :
    (∑ y, walk L r x y * offer N g β w x y) ≤ walk L r x x + M := by
  have hh := sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (oneBody_le h x y) (walk_nonneg hr x y)
  rw [← sum_mul,walk_row,one_mul] at hh
  simp only [offer,mul_add,sum_add_distrib,sameSite,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  linarith only [hh]

theorem offer_trace (N : ℕ) (g β r : ℝ) (w : Landscape L) (x y : Site L) :
    (total (extH N g w) β)⁻¹ *
      (thermal (extH N g w) (β-r) * (thermal (extH N g w) r * ann N y * (ann N x)ᵀ)).trace =
      offer N g β w x y := by
  rw [Matrix.mul_assoc (thermal _ r),← Matrix.mul_assoc, ← thermal_add (ext_symm _ _ _),
    sub_add_cancel,← offer_eq]
  change _ = (Gibbs (extH N g w) β * (ann N y * (ann N x)ᵀ)).trace
  rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem reverse_bound {g ω r β M : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (hr : 0 ≤ r) (hβ : r ≤ β) (h : ∀ y, occupationMean N g β w y ≤ M) (x : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β r ≤
      Real.exp (ω*r) * (walk L r x x + M) := by
  let V := Real.exp (ω*r) • (∑ y, walk L r x y • (thermal (extH N g w) r * ann N y))
  have hv (i j) : (ann N x * thermal (extH (N+1) g w) r) i j ≤ V i j := by
    simp only [V,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact ann_walk hg w hw hr x i j
  have hh := plus_trace_mono _ (ann N x)ᵀ (thermal_ext_nonneg g w (sub_nonneg.mpr hβ))
    (fun i j => ann_nonneg x j i) hv
  rw [reverseMass]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (total_pos (ext_symm _ _ _) β).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (diffuse_offer h hr x) (Real.exp_pos _).le)
  simp only [V, Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_smul,trace_smul,
    trace_sum,smul_eq_mul,mul_sum]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [← offer_trace N g β r w x y]; ring)

def siteCost (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :=
  (∑ j, (spread N g β w x (x+step L j) + spread N g β w x (x-step L j))) / 2 +
    g * contactMean N g β w x

theorem contactMean_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L) (x : Site L) :
    0 ≤ contactMean N g β w x := by
  apply testAvg_nonneg _ _ hb
  intro m
  rcases Nat.eq_zero_or_pos (occ m x) with h|h
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))

theorem siteCost_pos (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (x : Site L) : 0 ≤ siteCost N g β w x :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ =>
    add_nonneg (spread_pos _ _ _ _ _ _) (spread_pos _ _ _ _ _ _)) (by norm_num))
    (mul_nonneg hg (contactMean_nonneg _ _ hb _ _))

theorem siteCost_eq (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :
    meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w x) =
    (lap L *ᵥ occupationMean (N+1) g β w) x / 2 +
    siteCost (N+1) g β w x + w x * occupationMean (N+1) g β w x := by
  rw [change_eq,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,ann_contact]
  simp only [Matrix.mul_sum,Matrix.mul_add,cre_ann,map_sub,map_add,map_smul,smul_eq_mul,
    map_sum,meanOp_diag,lap_vec,siteCost,spread,oneBody,contactMean,occupationMean,sum_add_distrib,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
  ring

end BH

end

/-!
## A number-preserving double commutator for a smoothed donor
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Lowering (L N : ℕ) := Matrix (Fock L N) (Fock L (N+1)) ℝ

def bracket (x y : Site L) : Lowering L N →ₗ[ℝ] Lowering L N where
  toFun C := C * hop (N+1) x y - hop N x y * C
  map_add' A D := by simp only [Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' r A := by simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

theorem bracket_ann (N : ℕ) (x y i : Site L) :
    bracket x y (ann N i) = sameSite i x • ann N y := by
  change ann N i * hop (N+1) x y - hop N x y * ann N i = _
  rw [ann_hop,add_sub_cancel_left]

theorem ad_hop (N : ℕ) (x y i j : Site L) :
    ad (hop N i j) (hop N x y) =
      sameSite j x • hop N i y - sameSite i y • hop N x j := by
  cases N with
  | zero => simp [hop_zero,ad]
  | succ N =>
    have h := congrArg Matrix.transpose (ann_hop N y x i)
    rw [transpose_mul,transpose_add,transpose_mul,transpose_smul,hop_transpose,hop_transpose] at h
    rw [ad,← cre_ann N i j,Matrix.mul_assoc,ann_hop,Matrix.mul_add,
      ← Matrix.mul_assoc (hop _ x y),h,Matrix.add_mul,Matrix.mul_assoc,
      Matrix.mul_smul,Matrix.smul_mul,cre_ann,cre_ann]
    abel

theorem hop_ann_right (N : ℕ) (x y z : Site L) :
    hop N x y * ann N z = hop N x z * ann N y := by
  cases N with
  | zero => simp [hop_zero]
  | succ N => rw [← cre_ann,← cre_ann,Matrix.mul_assoc,Matrix.mul_assoc,ann_ann N y z]

theorem bracket_contact (N : ℕ) (x y i : Site L) :
    bracket x y (hop N i i * ann N i) =
      (2 * sameSite i x) • (hop N i i * ann N y) -
       sameSite i y • (hop N x i * ann N i) := by
  have he := ad_hop N x y i i
  rw [ad] at he
  have hs := eq_add_of_sub_eq he
  change (hop N i i * ann N i) * hop (N+1) x y - hop N x y * (hop N i i * ann N i) = _
  rw [Matrix.mul_assoc,ann_hop,Matrix.mul_add,← Matrix.mul_assoc,hs,Matrix.add_mul,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hop_ann_right N i y,
    Matrix.mul_assoc,two_mul,add_smul]
  abel

def oneSite (w : Landscape L) := lap L + diagonal w

theorem oneSite_vec (w f : Landscape L) (x : Site L) :
    (oneSite w *ᵥ f) x = (lap L *ᵥ f) x + w x * f x := by
  rw [oneSite,add_mulVec,Pi.add_apply,mulVec_diagonal]

theorem oneSite_entry (w : Landscape L) (i x : Site L) :
    oneSite w i x = (6+w i)*sameSite i x -
      ∑ j, (sameSite (i+step L j) x + sameSite (i-step L j) x) := by
  have hs := oneSite_vec w (fun z => sameSite z x) i
  rw [lap_vec] at hs
  have he : (oneSite w *ᵥ (fun z => sameSite z x)) i = oneSite w i x := by
    simp [mulVec,dotProduct,sameSite]
  rw [he] at hs
  linarith only [hs]

theorem bracket_change (N : ℕ) (g : ℝ) (w : Landscape L) (x y i : Site L) :
    bracket x y (changeOne N g w i) =
      oneSite w i x • ann N y +
        (2*g*sameSite i x) • (hop N i i * ann N y) -
        (g * sameSite i y) • (hop N x i * ann N i) := by
  rw [change_eq,map_sub,map_add,map_smul,map_smul,bracket_ann,bracket_contact,
    map_sum,oneSite_entry,sub_smul,sum_smul]
  simp only [map_add,bracket_ann,add_smul,smul_sub,smul_smul]
  rw [show g * (2*sameSite i x) = 2*g*sameSite i x by ring]
  abel

theorem ad_change (N : ℕ) (g : ℝ) (w : Landscape L) (x i : Site L) :
    ad (extH (N+1) g w) (hop (N+1) x i) =
      (changeOne N g w x)ᵀ * ann N i - (ann N x)ᵀ * changeOne N g w i := by
  rw [ad,← cre_ann,← change_transpose,changeOne,Matrix.sub_mul,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

theorem ad_product (x y : Site L) (A C : Lowering L N) :
    ad (hop (N+1) x y) (Aᵀ * C) =
      (bracket y x A)ᵀ * C - Aᵀ * bracket x y C := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,transpose_sub,transpose_mul,
    hop_transpose,Matrix.sub_mul,Matrix.mul_sub,ad,Matrix.mul_assoc]
  abel

def bodyRate (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w y)

def triple (N : ℕ) (g β : ℝ) (w : Landscape L) (x i j y : Site L) :=
  meanOp (N+1) g β w ((ann N x)ᵀ * (hop N i j * ann N y))

theorem triple_nn (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L)
    (x i j y : Site L) : 0 ≤ triple N g β w x i j y := by
  apply meanOp_nonneg g hb
  intro m n
  rw [Matrix.mul_apply]
  refine sum_nonneg fun k _ => mul_nonneg (ann_nonneg x k m) ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun a _ => mul_nonneg (hop_nonneg _ _ _ _) (ann_nonneg _ _ _)

theorem rate_flip (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    meanOp (N+1) g β w ((changeOne N g w x)ᵀ * ann N y) = bodyRate N g β w y x := by
  rw [← meanOp_T,transpose_mul,transpose_transpose]
  rfl

theorem exchange_trial (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (x y i j : Site L) :
    meanOp (N+1) g β w
      (ad (hop (N+1) j y) (ad (extH (N+1) g w) (hop (N+1) x i))) ≤
      (oneSite w x y * oneBody (N+1) g β w j i +
        2*g*sameSite x y * triple N g β w j x x i -
        sameSite x y * bodyRate N g β w j i) +
      (oneSite w i j * oneBody (N+1) g β w x y +
        2*g*sameSite i j * triple N g β w x i i y -
        sameSite i j * bodyRate N g β w y x) := by
  rw [ad_change,show ad (hop (N+1) j y) (_ - _) =
      ad (hop (N+1) j y) ((changeOne N g w x)ᵀ * ann N i) -
      ad (hop (N+1) j y) ((ann N x)ᵀ * changeOne N g w i) by
        rw [ad,ad,ad,Matrix.mul_sub,Matrix.sub_mul]; abel,
    ad_product,ad_product]
  simp only [bracket_ann,bracket_change,transpose_smul,transpose_add,transpose_sub,
    transpose_mul,hop_transpose,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,cre_ann,map_add,map_sub,map_smul,smul_eq_mul,rate_flip]
  have hh := mul_nonneg (mul_nonneg hg (same_nonneg x j)) (triple_nn N g hb w x x y i)
  have hh' := mul_nonneg (mul_nonneg hg (same_nonneg i y)) (triple_nn N g hb w x j i i)
  unfold oneBody bodyRate triple at *
  linarith only [hh,hh']

end BH

end

/-!
## Averaging exchange trials against heat kernels
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def blockSum (P : Orb L) : (Site L → Site L → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, ∑ y, P x y * f x y
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_left_comm c]

theorem blockSum_eq (P : Orb L) (f : Site L → Site L → ℝ) :
    blockSum P f = ∑ x, ∑ y, P x y * f x y := rfl

theorem blockSum_rev {P : Orb L} (hp : Pᵀ = P) (f : Site L → Site L → ℝ) :
    blockSum P (fun x y => f y x) = blockSum P f := by
  rw [blockSum_eq,blockSum_eq,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg (· * f x y) (congrArg (fun M : Orb L => M x y) hp)

theorem blockSum_add (P : Orb L) (f g : Site L → Site L → ℝ) :
    blockSum P (fun x y => f x y + g x y) = blockSum P f + blockSum P g := map_add _ _ _

theorem blockSum_factor (P : Orb L) (f g : Site L → Site L → ℝ) (a b : ℝ) :
    blockSum P (fun x y => a*f x y + b*g x y) = a*blockSum P f + b*blockSum P g := by
  simp only [blockSum_eq,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm a,mul_left_comm b]

theorem blockSum_comm (A D : Orb L) (f : Site L → Site L → Site L → Site L → ℝ) :
    blockSum A (fun x y => blockSum D (f x y)) =
      blockSum D (fun i j => blockSum A (fun x y => f x y i j)) := by
  simp only [blockSum_eq,mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem blockSum_mono {P : Orb L} (hp : ∀ x y, 0 ≤ P x y) {f g : Site L → Site L → ℝ}
    (h : ∀ x y, f x y ≤ g x y) : blockSum P f ≤ blockSum P g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (hp x y)

def packet (p : Landscape L) : Orb L := Matrix.of fun x y => p x * p y

theorem packet_symm (p : Landscape L) : (packet p)ᵀ = packet p := by
  ext
  exact mul_comm _ _

def transferOp (N : ℕ) (p f : Landscape L) :=
  ∑ x, ∑ i, (p x*f i) • hop N x i

def components (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :=
  meanOp N g β w (ad (hop N j y) (ad (extH N g w) (hop N x i)))

theorem ad_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : SqR ι) (u : κ → SqR ι) :
    ad A (∑ i, u i) = ∑ i, ad A (u i) := by simp only [ad,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]

theorem sum_ad {ι κ : Type} [Fintype ι] [Fintype κ] (A : SqR ι) (u : κ → SqR ι) :
    ad (∑ i, u i) A = ∑ i, ad (u i) A := by simp only [ad,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]

theorem ad_scale {ι : Type} [Fintype ι] (A D : SqR ι) (b : ℝ) :
    ad A (b • D) = b • ad A D ∧ ad (b • A) D = b • ad A D := by
  simp only [ad,Matrix.mul_smul,Matrix.smul_mul,smul_sub,and_self]

theorem transfer_sum (N : ℕ) (g β : ℝ) (w p f : Landscape L) :
    meanOp N g β w (ad (transferOp N p f)ᵀ (ad (extH N g w) (transferOp N p f))) =
      blockSum (packet p) (fun x y => blockSum (packet f) (components N g β w x y)) := by
  simp only [transferOp,transpose_sum,transpose_smul,hop_transpose,ad_sum,
    (ad_scale _ _ _).1,sum_ad,(ad_scale _ _ _).2,map_sum,map_smul,smul_eq_mul,
    blockSum_eq,mul_sum,packet,of_apply,components]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem smooth_sign (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (w p : Landscape L)
    {t : ℝ} (_ht : 0 ≤ t) :
    0 ≤ blockSum (packet p) (fun x y =>
      blockSum (walk L t) (components N g β w x y)) := by
  let f := fun z i => walk L (t/2) z i
  have hm (C : Site L → Site L → ℝ) :
      blockSum (walk L t) C = ∑ z, blockSum (packet (f z)) C := by
    have he (i j) : walk L t i j = ∑ z, f z i * f z j := by
      unfold f
      simp_rw [fun z => walk_symm (t/2) z i]
      rw [← Matrix.mul_apply,← walk_add,add_halves]
    simp only [blockSum_eq,he,sum_mul,packet,of_apply]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  simp_rw [hm]
  rw [show (fun x y => ∑ z, blockSum (packet (f z)) (components N g β w x y)) =
    ∑ z, (fun x y => blockSum (packet (f z)) (components N g β w x y)) by
      ext x y; simp, map_sum]
  refine sum_nonneg fun z _ => ?_
  rw [← transfer_sum]
  exact double_ad (ext_symm _ _ _) _ hb

def localMix (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :=
  oneSite w x y * oneBody (N+1) g β w i j +
  2*g*sameSite x y * triple N g β w i x x j -
  sameSite x y * bodyRate N g β w i j

def mixing (N : ℕ) (g β : ℝ) (w : Landscape L) (P Q : Orb L) :=
  blockSum P (fun x y => blockSum Q (localMix N g β w x y))

theorem localMix_symm (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :
    localMix N g β w x y j i =
      oneSite w x y * oneBody (N+1) g β w i j +
      2*g*sameSite x y * triple N g β w i x x j -
      sameSite x y * bodyRate N g β w j i := by
  rw [localMix,oneBody_symm (N+1) _ _ _ j i]
  have he : triple N g β w j x x i = triple N g β w i x x j := by
    rw [triple,← meanOp_T,transpose_mul,transpose_mul,transpose_transpose,
      hop_transpose,Matrix.mul_assoc]
    rfl
  rw [he]

theorem walk_T (L : ℕ) (t : ℝ) : (walk L t)ᵀ = walk L t := by
  ext x y
  exact walk_symm t _ _

theorem smooth_exchange (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β)
    (w p : Landscape L) (hp : ∀ x, 0 ≤ p x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mixing N g β w (packet p) (walk L t) + mixing N g β w (walk L t) (packet p) := by
  let f := localMix N g β w
  have he (x y i j : Site L) :
      components (N+1) g β w x y i j ≤ f x y j i + f i j y x := by
    unfold f
    rw [localMix_symm N _ _ _ i j x y]
    exact exchange_trial N hg hb.le w x y i j
  apply (smooth_sign (N+1) g hb w p ht).trans
  have hm (x y : Site L) : blockSum (walk L t) (components (N+1) g β w x y) ≤
       blockSum (walk L t) (f x y) + blockSum (walk L t) (fun i j => f i j y x) := by
    have hh := blockSum_mono (walk_nonneg ht) (he x y)
    rwa [blockSum_add,blockSum_rev (walk_T _ _) (f x y)] at hh
  have hk := blockSum_mono (P := packet p) (fun x y => mul_nonneg (hp x) (hp y)) hm
  rw [blockSum_add,blockSum_comm (packet p) (walk L t) (fun x y i j => f i j y x)] at hk
  simp_rw [fun i j => blockSum_rev (packet_symm p) (f i j)] at hk
  exact hk

def localPair (N : ℕ) (g β : ℝ) (w : Landscape L) (Q : Orb L) (x : Site L) :=
  blockSum Q (fun i j => triple N g β w i x x j)

theorem mixing_eq (N : ℕ) (g β : ℝ) (w : Landscape L) (P Q : Orb L) :
    mixing N g β w P Q =
      blockSum P (fun x y => oneSite w x y) * blockSum Q (oneBody (N+1) g β w) +
      2*g*(∑ x, P x x * localPair N g β w Q x) -
      P.trace * blockSum Q (bodyRate N g β w) := by
  have he (x y : Site L) : blockSum Q (localMix N g β w x y) =
      oneSite w x y * blockSum Q (oneBody (N+1) g β w) +
        (2*g*sameSite x y) * localPair N g β w Q x -
        sameSite x y * blockSum Q (bodyRate N g β w) := by
    simp only [localMix,localPair,blockSum_eq,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_sum]
    congr 1
    · congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mixing,he,blockSum_eq P,trace,diag_apply,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,sameSite,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,one_mul,
    sum_ite_eq,mem_univ,ite_true,sum_mul,mul_sum]
  simp only [mul_assoc]
  exact congrArg (fun z => _ + z - _) (sum_congr rfl fun x _ => by ring)

end BH

end

/-!
## On-diagonal heat-kernel estimate via Neumann comparison and the occupation sum
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem lap_form (v : Landscape L) :
    v ⬝ᵥ lap L *ᵥ v = ∑ j, ∑ x, (v (x+step L j) - v x)^2 := by
  have he (a : Site L) :
      (∑ x, (v (x+a)-v x)^2) = ∑ x, v x * (2*v x - (v (x+a) + v (x-a))) := by
    have h₁ : ∑ x, v (x+a)^2 = ∑ x, v x^2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => v x^2)
    have h₂ : (∑ x, v x * v (x-a)) = ∑ x, v (x+a)*v x := by
      rw [← Equiv.sum_comp (Equiv.addRight a)]
      simp only [Equiv.coe_addRight,add_sub_cancel_right]
    simp only [sub_sq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum,
      h₁,h₂,mul_left_comm (v _) 2,mul_comm (v _) (v (_+a)), ← sq, mul_assoc (2:ℝ)]
    ring
  simp_rw [he]
  rw [sum_comm]
  simp only [dotProduct,lap_vec,sum_sub_distrib,← mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem lap_neumann (n : ℕ) (v : Landscape L) :
    v ⬝ᵥ boxLap L n *ᵥ v ≤ v ⬝ᵥ lap L *ᵥ v := by
  rw [lap_form,boxLap,Matrix.sum_mulVec,dotProduct_sum]
  refine sum_le_sum fun j _ => ?_
  rw [axis_form]
  exact sum_le_sum fun _ _ => by split <;> first | exact sq_nonneg _ | rw [sq]

theorem total_mono {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A D : SqR ι} (hA : Aᵀ = A) (hD : Dᵀ = D) {t : ℝ} (ht : 0 < t)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ D *ᵥ v ≤ v ⬝ᵥ A *ᵥ v) : total A t ≤ total D t := by
  have hp := pot_comparison hA hD ht
  have hn : (Gibbs A t * (D - A)).trace ≤ 0 := by
    obtain ⟨U,E,hu,ha⟩ := split_real hA
    rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,thermal_form hu ha, trace_spectral]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (total_pos hA t).le)
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (weight_pos _ _).le ?_
    rw [sub_mulVec,dotProduct_sub]
    exact sub_nonpos.mpr (h _)
  have hl := sub_nonpos.mp (hp.trans hn)
  rw [pot,pot,div_le_div_iff_of_pos_right ht,neg_le_neg_iff] at hl
  exact (Real.log_le_log_iff (total_pos hA t) (total_pos hD t)).mp hl

theorem box_spectral {n : ℕ} (b : BoxModes univ (boxLap L n)) :
    boxLap L n = b.R * diagonal b.e * b.Rᵀ := by
  rw [← b.spec,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp b.ortho,one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp b.ortho,mul_one]

theorem walk_total (L : ℕ) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    total (lap L) a ≤ 1 + 7/2 * volume L / w^3 := by
  let b := fullModes L
  have hp := (pow_pos hw 2).trans_le ha
  have hd : (boxLap L (L+3))ᵀ = boxLap L (L+3) := by
    rw [box_spectral b,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
      Matrix.mul_assoc]
  apply (total_mono (lap_symm L) hd hp (lap_neumann _)).trans
  rw [total_form b.ortho (box_spectral b)]
  apply le_trans _ (add_le_add le_rfl (bose_volume L hw ha))
  rw [← sum_erase_add _ _ (mem_univ b.z),b.constant,weight,mul_zero,Real.exp_zero,add_comm]
  refine add_le_add le_rfl ?_
  rw [← sum_erase_add _ _ (mem_univ b.z),show (fullModes L).e b.z = 0 from b.constant,
    mul_zero,bose_zero,add_zero]
  refine sum_le_sum fun i hi => ?_
  have ha' := mul_pos hp (b.positive _ hi)
  rw [weight,neg_mul,Real.exp_neg,← one_div,bose]
  exact one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha'))
    (sub_le_self _ zero_le_one)

theorem walk_return (x : Site L) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    walk L a x x ≤ 1/volume L + 7/2 / w^3 := by
  have ht : total (lap L) a = volume L * walk L a x x := by
    unfold total
    change ∑ y, walk L a y y = _
    have hh (y : Site L) : walk L a y y = walk L a x x := by
      simpa only [add_sub_cancel] using walk_shift a x x (y-x)
    rw [sum_congr rfl (fun y _ => hh y), sum_const,nsmul_eq_mul,card_univ]
    rfl
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [← ht,mul_add,mul_one_div_cancel (volume_pos L).ne']
  convert walk_total L hw ha using 1
  ring

end BH

end

/-!
## The kinetic price and the retained population of a heat average
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem block_trace (P : Orb L) (f : Site L → Site L → ℝ) (hf : ∀ x y, f x y = f y x) :
    blockSum P f = (P * Matrix.of f).trace := by
  simp only [blockSum_eq,trace,diag_apply,Matrix.mul_apply,of_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hf x y]

theorem lap_block (f : Site L → Site L → ℝ) :
    blockSum (lap L) f = ∑ x, (lap L *ᵥ f x) x := by
  rw [blockSum_eq]
  exact sum_congr rfl fun x _ => rfl

theorem block_kinetic (N : ℕ) (g β : ℝ) (w : Landscape L) :
    blockSum (lap L) (oneBody N g β w) = meanK N g β w := by
  have hh (v : Site L) :
      (∑ a, oneBody N g β w a (a-v)) = coh N g β w v := by
    have he := coh_pair N g β w v 0
    simpa only [coh,sub_eq_add_neg,add_zero,zero_add,neg_zero] using he
  rw [lap_block,coh_kinetic]
  simp only [lap_vec,sum_sub_distrib,← mul_sum,oneBody_trace]
  rw [sum_comm]
  simp only [sum_add_distrib,hh,incoh,sum_sub_distrib,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  unfold coh
  ring

theorem tangent_block {ι : Type} [Fintype ι] [DecidableEq ι] {A D : SqR ι}
    (ha : Aᵀ = A) (hd : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ D *ᵥ v) (t : ℝ) :
    D.trace - t * (A * D).trace ≤ (thermal A t * D).trace := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_form hu he]
  have hz : U * diagonal (fun i => weight (E i) 0) * Uᵀ = 1 := by
    rw [← thermal_form hu he, evolution_zero]
  have h0 : D.trace = ∑ i, weight (E i) 0 * U.col i ⬝ᵥ D *ᵥ U.col i := by
    rw [← trace_spectral,hz,one_mul]
  rw [h0,he,trace_spectral,trace_spectral,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (hd _)
  simp only [weight,zero_mul,neg_zero,Real.exp_zero,sub_eq_add_neg,neg_mul,add_comm]
  exact Real.add_one_le_exp _

theorem matrix_oneBody (N : ℕ) (g β : ℝ) (w : Landscape L) (v : Landscape L) :
    0 ≤ v ⬝ᵥ Matrix.of (oneBody N g β w) *ᵥ v := by
  obtain ⟨ι,inst,f,hf⟩ := oneBody_gram N g β w
  let C : Matrix (Site L) ι ℝ := Matrix.of f
  have he : Matrix.of (oneBody N g β w) = C*Cᵀ := by
    ext x y
    exact hf x y
  rw [he,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem block_floor (N : ℕ) (g β : ℝ) (w : Landscape L) (t : ℝ) :
    N - t*meanK N g β w ≤ blockSum (walk L t) (oneBody N g β w) := by
  have hh := tangent_block (lap_symm L) (matrix_oneBody N g β w) t
  have he : (Matrix.of (oneBody N g β w)).trace = N := oneBody_trace _ _ _ _
  rw [he,← block_trace _ _ (oneBody_symm _ _ _ _),← block_trace _ _ (oneBody_symm _ _ _ _),
    block_kinetic] at hh
  exact hh

theorem block_ceiling (N : ℕ) (g β : ℝ) (w : Landscape L) {t : ℝ} (ht : 0 ≤ t) :
    blockSum (walk L t) (oneBody N g β w) ≤ N := by
  have he := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    mul_nonneg (walk_nonneg ht x y) (spread_pos N g β w x y)
  have hx : ∑ x, ∑ y, walk L t x y * occupationMean N g β w x = N := by
    simp only [← sum_mul,walk_row,one_mul,occupationMean_sum]
  have hy : ∑ x, ∑ y, walk L t x y * occupationMean N g β w y = N := by
    rw [sum_comm]
    simp only [← sum_mul,walk_col,one_mul,occupationMean_sum]
  simp only [spread,mul_sub,mul_add,sum_const_zero,sum_sub_distrib,sum_add_distrib,hx,hy,
    mul_left_comm (walk L t _ _) 2,← mul_sum] at he
  rw [blockSum_eq]
  linarith only [he]

theorem split_energy (u t : ℝ) :
    t*(weight u t*u) ≤ weight u (t/2) := by
  have he : t*u ≤ Real.exp (t*u/2) := by
    rcases le_total (t*u) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    rw [show t*u/2 = t*u/4 + t*u/4 by ring,Real.exp_add,← sq]
    have hp := pow_le_pow_left₀ (by linarith only [h]) (Real.add_one_le_exp (t*u/4)) 2
    linarith only [hp,sq_nonneg (t*u/4-1)]
  apply le_trans (le_of_eq (show t*(weight u t*u) = t*u*weight u t by ring))
  apply le_trans (mul_le_mul_of_nonneg_right he (weight_pos _ _).le)
  unfold weight
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1;ring)

theorem thermal_half_trace {ι : Type} [Fintype ι] [DecidableEq ι] {A : SqR ι} (ha : Aᵀ = A)
    (t : ℝ) : t * (thermal A t * A).trace ≤ total A (t/2) := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_form hu he,total_form hu he,he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U,hu,one_mul,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,
    trace_mul_comm,Matrix.mul_assoc,hu,mul_one]
  simp only [trace,diag_apply,diagonal_apply_eq,mul_sum]
  exact sum_le_sum fun _ _ => split_energy _ _

theorem walk_energy (w : Landscape L) {d : ℝ} (hw : ∀ x, w x ≤ d)
    {t : ℝ} (ht : 0 < t) :
    blockSum (walk L t) (fun x y => oneSite w x y) ≤
      total (lap L) (t/2) / t + d*(walk L t).trace := by
  have hh : blockSum (walk L t) (fun x y => lap L x y) ≤ total (lap L) (t/2)/t := by
    rw [block_trace _ (fun x y => lap L x y) (fun x y => congrArg (fun P : Orb L => P y x) (lap_symm L)),
      le_div_iff₀ ht,mul_comm]
    exact thermal_half_trace (lap_symm L) t
  apply le_trans _ (add_le_add_left hh _)
  simp only [oneSite,blockSum_eq,Matrix.add_apply,diagonal_apply,mul_ite,mul_zero,mul_add,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true,trace,diag_apply,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun x _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hw x) (walk_nonneg ht.le _ _)

end BH

end
/-!
## Particle and contact bounds for packets and heat averages
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem count_hops (N : ℕ) (L : ℕ) :
    ∑ x : Site L, hop N x x = (N : ℝ) • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply,number,Matrix.diagonal_apply_eq,← Nat.cast_sum,
      occupation_sum,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  simp [number,h,Matrix.sum_apply]

theorem triple_mid (N : ℕ) (g β : ℝ) (w : Landscape L) (i j : Site L) :
    ∑ x, triple N g β w i x x j = N*oneBody (N+1) g β w i j := by
  unfold triple
  rw [← map_sum,← Matrix.mul_sum,← Matrix.sum_mul,count_hops,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,cre_ann,map_smul]
  rfl

theorem triple_diag (N : ℕ) (g β : ℝ) (w : Landscape L) (x i : Site L) :
    triple N g β w i x x i = triple N g β w x i i x := by
  unfold triple
  have he := congrArg Matrix.transpose (hop_ann_right N x i x)
  rw [transpose_mul,transpose_mul,hop_transpose,hop_transpose] at he
  rw [← Matrix.mul_assoc,← he,Matrix.mul_assoc,hop_ann_right N i x i]

theorem localPair_sum (N : ℕ) (g β : ℝ) (w : Landscape L) (P : Orb L) :
    (∑ x, localPair N g β w P x) = N*blockSum P (oneBody (N+1) g β w) := by
  simp only [localPair,blockSum_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Site L))) (f := fun x j =>
    P _ j * triple N g β w _ x x j)]
  simp only [← mul_sum,triple_mid]
  simp only [mul_sum,mul_left_comm (N:ℝ)]

theorem triple_bound (N : ℕ) (g β : ℝ) (w : Landscape L) (x i j : Site L) :
    2*triple N g β w i x x j ≤ triple N g β w i x x i + triple N g β w j x x j := by
  have he := sand_nonneg g β w x (ann N i - ann N j)
  rw [transpose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    map_sub,map_sub,map_sub,← meanOp_T _ _ _ ((ann N j)ᵀ * (hop N x x * ann N i)),
    transpose_mul,transpose_mul,transpose_transpose,hop_transpose,Matrix.mul_assoc] at he
  unfold triple
  linarith only [he]

theorem localPair_walk (N : ℕ) (g β : ℝ) (w : Landscape L) {t : ℝ} (ht : 0 ≤ t)
    (x : Site L) : localPair N g β w (walk L t) x ≤ N*occupationMean (N+1) g β w x := by
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (triple_bound N g β w x i j) (walk_nonneg ht i j)
  simp only [mul_add,sum_add_distrib] at he
  have hl : (∑ i, ∑ j, walk L t i j * triple N g β w i x x i) =
      N*occupationMean (N+1) g β w x := by
    simp only [← sum_mul,walk_row,one_mul,fun i => triple_diag N g β w x i,triple_mid]
    rfl
  have hr : (∑ i, ∑ j, walk L t i j * triple N g β w j x x j) =
      N*occupationMean (N+1) g β w x := by
    rw [sum_comm]
    simp only [← sum_mul,walk_col,one_mul,fun i => triple_diag N g β w x i,triple_mid]
    rfl
  rw [hl,hr] at he
  simp only [localPair, blockSum_eq]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (↑N * occupationMean _ _ _ _ _)]
  simpa only [mul_sum,mul_left_comm (2:ℝ)] using he

theorem packet_value (p : Landscape L) (f : Site L → Site L → ℝ) :
    blockSum (packet p) f = ∑ x, p x * ∑ y, p y * f x y := by
  simp only [packet,blockSum_eq,Matrix.of_apply,mul_sum,mul_assoc]

theorem packet_trace (p : Landscape L) : (packet p).trace = weightSize p := by
  simp only [packet,weightSize,trace,diag_apply,of_apply,sq]

theorem packet_one (p : Landscape L) {g β M : ℝ} {w : Landscape L}
    (hp : ∀ x, 0 ≤ p x) (h : ∀ x, occupationMean N g β w x ≤ M) :
    blockSum (packet p) (oneBody N g β w) ≤ M * (∑ x, p x)^2 := by
  rw [packet_value]
  apply le_trans _ (le_of_eq (show (∑ x, p x * ∑ y, p y * M) = M * (∑ x, p x)^2 by
    simp only [← sum_mul]; ring))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (oneBody_le h _ _) (hp y)) (hp x)

theorem packet_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w p : Landscape L)
    (hp : ∀ x, 0 ≤ p x) : 0 ≤ blockSum (packet p) (oneBody N g β w) :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hp x) (hp y)) (oneBody_nonneg _ _ hb _ _ _)

theorem packet_field (w p : Landscape L) {d : ℝ} (h : ∀ x, w x ≤ d) :
    blockSum (packet p) (fun x y => oneSite w x y) ≤
      p ⬝ᵥ lap L *ᵥ p + d*weightSize p := by
  rw [packet_value, dotProduct,weightSize,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp_rw [mul_comm (p _) (oneSite _ _ _)]
  change p x * (oneSite w *ᵥ p) x ≤ _
  rw [oneSite_vec]
  linarith only [mul_le_mul_of_nonneg_right (h x) (sq_nonneg (p x))]

theorem lap_vanish (p : Landscape L) : ∑ x, (lap L *ᵥ p) x = 0 := by
  simp only [lap_vec,sum_sub_distrib,← mul_sum]
  rw [sum_comm]
  have he (v : Site L) : ∑ x, p (x+v) = ∑ x, p x :=
    Equiv.sum_comp (Equiv.addRight v) p
  simp only [sub_eq_add_neg,sum_add_distrib,he,sum_const,card_univ,nsmul_eq_mul,Axis,
    Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem rate_one (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (hw : ∀ z, 0 ≤ w z) (x y : Site L) :
    (lap L *ᵥ oneBody (N+1) g β w x) y ≤ bodyRate N g β w x y := by
  have h := mul_nonneg hg (triple_nn N g hb w x y y y)
  have hv := mul_nonneg (hw y) (oneBody_nonneg (N+1) g hb w x y)
  simp only [bodyRate,change_eq,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_sum,
    Matrix.mul_smul,map_sub,map_add,map_sum,map_smul,smul_eq_mul,cre_ann,
    lap_vec,oneBody,triple] at h hv ⊢
  linarith only [h,hv]

theorem packet_rate (N : ℕ) {g β M d : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β) (w p : Landscape L)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x, occupationMean (N+1) g β w x ≤ M) (hd : 0 ≤ d)
    (hl : ∀ x, (lap L *ᵥ p) x ≤ d * p x) :
    -(d * (M * (∑ x, p x)^2)) ≤ blockSum (packet p) (bodyRate N g β w) := by
  have he (x) : -(d * (M * ∑ y, p y)) ≤ ∑ y, p y * bodyRate N g β w x y := by
    apply le_trans _ (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (rate_one N hg hb w hw x y) (hp y))
    change _ ≤ p ⬝ᵥ lap L *ᵥ (oneBody (N+1) g β w x)
    rw [dotProduct_mulVec,← mulVec_transpose,lap_symm,dotProduct]
    have hs := sum_nonneg (s := univ) fun y _ => mul_nonneg (sub_nonneg.mpr (hl y))
      (sub_nonneg.mpr (oneBody_le h x y))
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,lap_vanish,zero_mul] at hs
    have hu := sum_nonneg (s := univ) fun y _ => mul_nonneg (hp y)
      (oneBody_nonneg (N+1) g hb w x y)
    simp only [mul_assoc d,← mul_sum] at hs
    linarith only [hs,mul_nonneg hd hu]
  rw [packet_value]
  apply le_trans _ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (hp x))
  rw [← sum_mul]
  exact le_of_eq (by ring)

end BH

end
