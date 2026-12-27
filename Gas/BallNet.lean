module

public import Gas.Packing

/-!
# Covering the crowded locations by a low-volume union of balls
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {d r J : ℝ} {Q : Finset (Site L)} {c : Site L}

theorem sep_self (x : Site L) : separation x x = 0 := by simp [separation,shell,radius]

theorem ball_net (S : Finset (Site L)) (hd : 0 ≤ d) :
    ∃ Q ⊆ S, Spaced Q id d ∧ ∀ x ∈ S, ∃ y ∈ Q, separation x y ≤ d := by
  let F := S.powerset.filter fun Q => Spaced Q id d
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image F Finset.card (by
    exact ⟨∅,mem_filter.mpr ⟨by simp,by simp [Spaced]⟩⟩)
  obtain ⟨hs,hp⟩ := mem_filter.mp hQ
  rw [mem_powerset] at hs
  refine ⟨Q,hs,hp,?_⟩
  intro x hx
  by_contra! h
  have hu : x ∉ Q := fun hh => by simpa only [sep_self,not_lt.mpr hd] using h x hh
  have he : insert x Q ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),?_⟩
    intro i hi j hj hn
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · exact (hn rfl).elim
    · exact h j hj'
    · exact (h i hi').trans_eq (sep_symm _ _)
    exact hp i hi' j hj' hn
  exact (Nat.lt_succ_self Q.card).not_ge (by simpa only [card_insert_of_notMem hu] using hmax _ he)

theorem net_count (hs : Q ⊆ region c r) (hp : Spaced Q id d)
    (hd : 1 ≤ d) (hl : d ≤ side L) (hr : d ≤ r) :
    (Q.card:ℝ) ≤ 2000*(r/d)^3 := by
  have he : nearby Q id c r = Q := filter_true_of_mem fun _ hx => mem_region.mp (hs hx)
  simpa only [he,mul_one] using hp.sparse.count zero_le_one hd hl c hr

def thick (X : Config L N) (Q : Finset (Site L)) (d J : ℝ) :=
  Q.filter fun y => J < ((census (2*d) y X).card:ℝ)

def coverPoints (d : ℝ) (Q : Finset (Site L)) := Q.biUnion (fun y => region y d)

def crowded (X : Config L N) (d J : ℝ) (x : Site L) : Prop := J < ((census d x X).card:ℝ)

theorem cover_contains (X : Config L N) {x : Site L} (he : ∃ y ∈ Q, separation x y ≤ d)
    (hx : crowded X d J x) : x ∈ coverPoints d (thick X Q d J) := by
  obtain ⟨y,hy,h⟩ := he
  rw [sep_symm] at h
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,mem_region.mpr h⟩
  apply lt_of_lt_of_le hx
  refine Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)
  linarith only [h,sep_triangle y x (X i),(mem_filter.mp hi).2]

theorem cover_subset (hs : Q ⊆ region c r) : coverPoints d Q ⊆ region c (r+d) := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
  exact mem_region.mpr ((sep_triangle _ _ _).trans
    (add_le_add (mem_region.mp (hs hy)) (mem_region.mp h)))

theorem cover_size (hd : 1 ≤ d) (Q : Finset (Site L)) :
    ((coverPoints d Q).card:ℝ) ≤ Q.card * (27*d^3) := by
  have hh : ((coverPoints d Q).card:ℝ) ≤ ((∑ y ∈ Q, (region y d).card:ℕ):ℝ) :=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum (s:=Q) fun y _ => spatial_card y hd).trans_eq (by simp))

theorem thick_count (X : Config L N) (hs : Q ⊆ region c r) (hp : Spaced Q id d)
    (hd : 1 ≤ d) (hl : d ≤ side L) (J : ℝ) :
    ((thick X Q d J).card:ℝ)*J ≤ ((census (r+2*d) c X).card:ℝ)*16000 := by
  let S := thick X Q d J
  let T := census (r+2*d) c X
  have hv (y) (hy : y ∈ S) : J ≤ ∑ i ∈ T, flag (separation (X i) y ≤ 2*d) := by
    rw [sum_flag]
    apply le_trans (mem_filter.mp hy).2.le
    apply Nat.cast_le.mpr
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact (sep_triangle c y (X i)).trans
        (add_le_add (mem_region.mp (hs (mem_filter.mp hy).1)) (mem_filter.mp hi).2)
    rw [sep_symm];exact (mem_filter.mp hi).2
  have he := sum_le_sum (s:=S) hv
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  simp only [sum_flag] at he
  have hu (i : Fin N) : ((nearby S id (X i) (2*d)).card:ℝ) ≤ 16000 := by
    have hp' := hp.sparse.subset (show S ⊆ Q from filter_subset _ _)
    have ht := zero_lt_one.trans_le hd
    exact (hp'.count zero_le_one hd hl (X i) (by linarith : d ≤ 2*d)).trans_eq
      (by rw [mul_div_cancel_right₀ _ ht.ne'];norm_num)
  exact he.trans ((sum_le_sum (s:=T) fun i _ => hu i).trans_eq (by simp [T]))

end Dilute
