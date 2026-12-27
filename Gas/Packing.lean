module

public import Gas.TipUpper

/-!
# Packing bounds for a periodic box, including repeated points
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def region (c : Site L) (r : ℝ) : Finset (Site L) := univ.filter fun x => separation c x ≤ r

theorem mem_region {c x : Site L} {r : ℝ} : x ∈ region c r ↔ separation c x ≤ r :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem region_lower (c : Site L) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ side L) :
    r^3 ≤ ((region c r).card:ℝ) := by
  have hn : ⌈r⌉₊ ≤ L+3 := Nat.ceil_le.mpr (by simpa [side] using hl)
  have he : (cube L ⌈r⌉₊).image (fun x => c+x) ⊆ region c r := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mem_region,sep_symm,separation,add_sub_cancel_left]
    obtain ⟨i,_,he⟩ := exists_mem_eq_sup (univ : Finset Axis) univ_nonempty
      (fun j => radius (y j))
    rw [shell,he]
    have hi := Nat.lt_ceil.mp ((cube_mem _ _).mp hy i)
    have hm := radius_nat L (y i).val
    rw [ZMod.natCast_zmod_val] at hm
    exact (Nat.cast_le.mpr hm).trans hi.le
  have hc := card_le_card he
  rw [card_image_of_injective _ (add_right_injective c),cube_card hn] at hc
  exact (pow_le_pow_left₀ hr (Nat.le_ceil r) 3).trans (by exact_mod_cast hc)

variable {ι : Type} {I : Finset ι} {X : ι → Site L} {r d J : ℝ}

def nearby (I : Finset ι) (X : ι → Site L) (c : Site L) (r : ℝ) :=
  I.filter (fun i => separation c (X i) ≤ r)

def Sparse (I : Finset ι) (X : ι → Site L) (d J : ℝ) : Prop :=
  ∀ i ∈ I, ((nearby I X (X i) d).card:ℝ) ≤ J

def Spaced (I : Finset ι) (X : ι → Site L) (d : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → d < separation (X i) (X j)

theorem Spaced.sparse (h : Spaced I X d) : Sparse I X d 1 := by
  intro i hi
  have he : nearby I X (X i) d ⊆ {i} := fun j hj => mem_singleton.mpr
    (Classical.byContradiction fun hh => (h i hi j (mem_filter.mp hj).1 (Ne.symm hh)).not_ge (mem_filter.mp hj).2)
  simpa only [card_singleton,Nat.cast_one] using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)

theorem Sparse.subset (h : Sparse I X d J) {S : Finset ι} (hs : S ⊆ I) : Sparse S X d J :=
  fun _ hi => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (h _ (hs hi))

theorem Sparse.ball (h : Sparse I X d J) (hj : 0 ≤ J) (c : Site L) :
    ((nearby I X c (d/2)).card:ℝ) ≤ J := by
  rcases (nearby I X c (d/2)).eq_empty_or_nonempty with he|⟨i,hi⟩
  · simpa [he] using hj
  apply le_trans _ (h i (mem_filter.mp hi).1)
  refine Nat.cast_le.mpr (card_le_card fun j hj' => mem_filter.mpr ⟨(mem_filter.mp hj').1,?_⟩)
  linarith only [(mem_filter.mp hi).2,(mem_filter.mp hj').2,sep_triangle (X i) c (X j),
    sep_symm (X i) c]

theorem Sparse.count (h : Sparse I X d J) (hj : 0 ≤ J) (hd : 1 ≤ d) (hl : d ≤ side L)
    (c : Site L) (hr : d ≤ r) :
    ((nearby I X c r).card:ℝ) ≤ 2000*J*(r/d)^3 := by
  have hp := zero_lt_one.trans_le hd
  have hb := hp.trans_le hr
  let S := nearby I X c r
  let T := region c (2*r)
  have h1 (i) (hi : i ∈ S) :
      (d/2)^3 ≤ ∑ x ∈ T, flag (separation x (X i) ≤ d/2) := by
    rw [sum_flag]
    apply (region_lower (X i) (half_pos hp).le ((half_le_self hp.le).trans hl)).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    rw [mem_region] at hx
    exact mem_filter.mpr ⟨mem_region.mpr (by
      linarith only [sep_triangle c (X i) x,(mem_filter.mp hi).2,hx,hr,hb]),by rwa [sep_symm]⟩
  have he := sum_le_sum (s:=S) h1
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  simp only [sum_flag] at he
  have hu := he.trans (sum_le_sum (s:=T) fun x _ =>
    (h.subset (show S ⊆ I from filter_subset _ _)).ball hj x)
  rw [sum_const,nsmul_eq_mul] at hu
  have hm := hu.trans (mul_le_mul_of_nonneg_right
    (spatial_card c (by linarith only [hd,hr] : 1 ≤ 2*r)) hj)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change ((S.card:ℝ)*d^3) ≤ _
  linarith only [hm,mul_nonneg hj (pow_nonneg hb.le 3)]

end Dilute
