module

public import Gas.RewireFlow

/-!
# Exact invariance of the endpoint measure at every marked subset
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}
open Trial Marks
namespace Brush.Ready
variable {p : Brush D} {z : Trial D}
variable (a : p.Ready z) (c : z.Point → z.Point) (u : Fin z.N → Bool)
variable {T I : Finset (Fin z.N)} {σ : Perm z.N}

theorem rescale_sum {Ω : Type} [Fintype Ω] (I : Finset (Fin N))
    (f g : Family Ω N → Family Ω N → ℝ)
    (h : ∀ w r, f w r = g (patch I r w) (patch I w r)) :
    ∑ w, uniformSum I (f w) = ∑ w, uniformSum I (g w) := by
  simp only [uniformSum,← mul_sum]
  let e := (splice I (Ω:=Ω)).trans (Equiv.prodComm _ _)
  have he := Fintype.sum_equiv e (fun x => f x.1 x.2) (fun x => g x.1 x.2)
    (fun x => h x.1 x.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [he]

theorem expand (hs : Within σ T) (F : z.Paths → ℝ) :
    (∑ w, z.S.value w * (p.data z c w u a).law.pm T *
      flag (agree z c w σ) * F w) =
      ∑ I, ∑ w, uniformSum I (fun r => a.flow c u T σ I w r * F w) := by
  rw [sum_comm (s:=(univ : Finset (Finset (Fin z.N))))]
  simp_rw [← a.outflow c u hs,sum_mul]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro I _
  rw [uniformSum,uniformSum,mul_assoc,← sum_mul]

theorem transport (hs : Within σ T) (F : z.X → z.X → ℝ) :
    (∑ w, z.S.value w * (p.data z c w u a).law.pm T *
      flag (agree z c w σ) * F (z.S.start w) (z.S.finish w ∘ σ)) =
    ∑ w, z.S.value w * (p.data z c w u a).law.pm T *
      flag (agree z c w σ.symm) * F (z.S.start w) (z.S.finish w) := by
  rw [a.expand c u hs (fun w => F (z.S.start w) (z.S.finish w ∘ σ)),
    a.expand c u hs.back (fun w => F (z.S.start w) (z.S.finish w))]
  apply sum_congr rfl
  intro I _
  apply rescale_sum
  intro w r
  rw [← a.reverse c u hs I w r]
  by_cases he : a.flow c u T σ I w r = 0
  · simp [he]
  obtain ⟨_,_,hr⟩ := a.flowing c u hs he
  rw [hr.source,hr.target]

def marked (T : Finset (Fin z.N)) (X Y : z.X) :=
  ∑ w, z.S.fixed w X Y * (a.marks c w).pm T

theorem marked_nn (T : Finset (Fin z.N)) (X Y : z.X) : 0 ≤ a.marked c T X Y :=
  sum_nonneg fun _ _ => mul_nonneg (z.S.fixed_nn _ _ _) ((a.marks c _).nn _)

theorem marked_sum (X Y : z.X) :
    ∑ T, a.marked c T X Y = z.S.matrix z.N X Y := by
  unfold marked
  rw [sum_comm,Segment.matrix,Matrix.of_apply]
  simp only [← mul_sum,Law.mass,mul_one]

theorem endpoint (T : Finset (Fin z.N)) (X Y : z.X) (σ : Perm z.N)
    (hc : ∀ i, c (X (σ i)) = c (X i)) :
    a.marked c T X (Y ∘ σ.symm) = (toss (Fin z.N)).avg fun u =>
      ∑ w, z.S.value w * (p.data z c w u a).law.pm T * flag (agree z c w σ) *
        flag (X = z.S.start w ∧ Y = z.S.finish w ∘ σ) := by
  unfold marked
  rw [Law.sum _ univ (fun w u => z.S.value w * (p.data z c w u a).law.pm T *
    flag (agree z c w σ) * flag (X = z.S.start w ∧ Y = z.S.finish w ∘ σ))]
  apply sum_congr rfl
  intro w _
  have he : Y ∘ σ.symm = z.S.finish w ↔ Y = z.S.finish w ∘ σ := by
    constructor
    · intro hh;rw [← hh];funext i;simp
    intro hh;rw [hh];funext i;simp
  by_cases h : X = z.S.start w ∧ Y = z.S.finish w ∘ σ
  · have ha : agree z c w σ := by unfold agree;rw [← h.1];exact hc
    rw [Segment.fixed,ite_eq_left (show X = z.S.start w ∧ Y ∘ σ.symm = z.S.finish w from ⟨h.1,he.mpr h.2⟩)]
    simp only [flag,ite_eq_left ha,ite_eq_left h,mul_one,Law.smul]
    rfl
  simp [Segment.fixed,he,h,flag,Law.const]

theorem invariant (hs : Within σ T) {X : z.X} (hc : ∀ i, c (X (σ i)) = c (X i))
    (Y : z.X) : a.marked c T X (Y ∘ σ.symm) = a.marked c T X Y := by
  rw [a.endpoint c T X Y σ hc]
  have h1 (i) : c (X ((1 : Perm z.N) i)) = c (X i) := rfl
  have hh := a.endpoint c T X Y 1 h1
  change a.marked c T X Y = _ at hh
  rw [hh]
  apply Law.congr
  intro u _
  rw [a.transport c u hs (fun x y => flag (X = x ∧ Y = y))]
  apply sum_congr rfl
  intro w _
  by_cases he : X = z.S.start w
  · have ht : agree z c w σ.symm := by
      intro i
      rw [← he,← hc (σ.symm i),Equiv.apply_symm_apply]
    have he' : agree z c w 1 := fun _ => rfl
    rw [show flag (agree z c w σ.symm) = flag (agree z c w 1) by simp [flag,ht,he']]
    rfl
  simp [flag,he]

end Brush.Ready

end Dilute
