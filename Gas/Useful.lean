module

public import Gas.CellScale
public import Gas.Sew
public import Gas.Quiet
public import Gas.MotionTest

/-!
# A single choice of marking parameters works on the whole common face
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N n k : ℕ} {D ε d : ℝ}
open Trial Marks Route
namespace Brush
variable {p : Brush D} {z : Trial D}

def defects (p : Brush D) (z : Trial D) (w : z.Paths) (c : z.Point) :=
  (census (extent D*z.h) c (z.S.start w)).filter fun i => ¬ p.usable z (fun _ => c) w i

structure Ample (p : Brush D) (d ε : ℝ) (z : Trial D) (w : z.Paths) : Prop where
  core : ∀ c, coreRate D * z.loadB ≤ ((census (coreRadius D*z.h) c (z.S.start w)).card:ℝ)
  cap : ∀ c, ((census (extent D*z.h) c (z.S.start w)).card:ℝ) ≤ d*z.loadB
  bad : ∀ c, ((p.defects z w c).card:ℝ) ≤ ε*z.loadB

theorem in_reject (z : Trial D) (A : ℝ) (c : z.Point) (P : z.Path → Prop) (w : z.Paths) (i) :
    i ∈ z.reject A c P w ↔ i ∈ census (A*z.h) c (z.S.start w) ∧ P (w i) := mem_filter

theorem few_defects {B H : ℝ} (hR : p.R = extent D + B) (hb : 1 ≤ B) (hh : H ≤ p.H)
    (w : z.Paths) (c : z.Point)
    (h1 : ((z.departures (extent D) B w c).card:ℝ) ≤ ε/4*z.loadB)
    (h2 : ((z.rough (extent D) p.R H c w).card:ℝ) ≤ ε/4*z.loadB)
    (h3 : z.quiet p.R p.K p.J p.M (ε/4) w) : ((p.defects z w c).card:ℝ) ≤ ε*z.loadB := by
  let F := z.unfit p.R p.K p.J p.M w
  let E := z.departures (extent D) B w c
  let Q := z.rough (extent D) p.R H c w
  have hs : p.defects z w c ⊆ (E ∪ Q) ∪ (F false c ∪ F true c) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hx := (mem_filter.mp hi).2
    by_contra h
    simp only [mem_union,not_or] at h
    have ha : separation (z.S.src (w i)) (z.S.dst (w i)) ≤ B*z.h :=
      le_of_not_gt fun hu => h.1.1 (mem_filter.mpr ⟨hi,hu⟩)
    have h0 : separation c (z.S.src (w i)) ≤ p.R*z.h :=
      hx.trans (mul_le_mul_of_nonneg_right (by linarith) z.a.hp.le)
    have h4 : separation c (z.S.dst (w i)) ≤ p.R*z.h := by
      apply (sep_triangle c (z.S.src (w i)) _).trans
      exact (add_le_add hx ha).trans_eq (by rw [hR,add_mul])
    have hm : z.motion (w i) ≤ H*z.h := le_of_not_gt fun hu =>
      h.1.2 ((in_reject z _ c _ w i).mpr ⟨hi,(z.in_zone _ _ _).mpr h4,hu⟩)
    have ht (b : Bool) : separation c (z.tips b w i) ≤ p.R*z.h := by
      cases b;exact h0
      exact h4
    have hf (b : Bool) : z.calm p.K p.J p.M w b (z.tips b w i) := by
      by_contra hn
      have he' : i ∈ F b c := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht b⟩,hn⟩
      cases b;exact h.2.1 he'
      exact h.2.2 he'
    exact he ⟨fun b => (hf b).1,ht,hm.trans (mul_le_mul_of_nonneg_right hh z.a.hp.le),
      fun b => (hf b).2⟩
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  apply (Nat.cast_le.mpr hc).trans
  simp only [Nat.cast_add]
  exact (add_le_add (add_le_add h1 h2) (add_le_add (h3 false c) (h3 true c))).trans_eq (by ring)

theorem provision (hd : 0 < D) (hε : 0 < ε) :
    ∃ p : Brush D, ∃ d > (0:ℝ), Typical (p.Ample d ε) := by
  have ha := extent_min hd
  have he : 0 < ε/4 := by positivity
  obtain ⟨d,hd',ha'⟩ := tip_upper hd ha false
  obtain ⟨B,hb,h1⟩ := stay_near hd ha he
  let R := extent D+B
  have hr : 1 ≤ R := by unfold R;linarith
  obtain ⟨H,hh,h2⟩ := motion_limit hd ha hr he
  obtain ⟨K,hK,J,hJ,M,hM,h3⟩ := quiet_bound hd hr he
  let H' := max H (motionNeeded D (2*R))
  let Z := rayFloor D (2*R) M/16
  let X := wingPeak D*102400000000*H'
  let Q := max K (X/Z)
  have hq : K ≤ Q := le_max_left _ _
  have hZ : 0 < Z := div_pos (rayFloor_pos _ _ _) (by norm_num)
  have hX : X/Q ≤ Z := by
    rw [div_le_iff₀ (by linarith : 0 < Q),mul_comm]
    exact (div_le_iff₀ hZ).mp (le_max_right _ _)
  let p : Brush D := ⟨R,K,J,M,H',Q,hd,hr,hK,hJ,hM,hh.trans_le (le_max_left _ _),
    le_max_right _ _,hq,hX⟩
  refine ⟨p,d,hd',((abundant hd).and (ha'.and (h1.and (h2.and h3)))).mono ?_⟩
  rintro z w ⟨hc,hu,h1',h2',h3'⟩
  exact ⟨hc,hu,fun c => few_defects (p:=p) rfl hb (le_max_left _ _) w c (h1' c) (h2' c) h3'⟩
end Brush

end Dilute
