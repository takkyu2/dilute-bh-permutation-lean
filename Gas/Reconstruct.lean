module

public import Gas.Spectrum

/-!
# Reconstruction of twisted traces and kinetic energy from matrix elements
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

def rankTag (e : Slots N k) (f h : Config L k → ℝ) := mark e f * tagFlat L e * mark e h

theorem rank_entry (e : Slots N k) (g β : ℝ) (f h : Config L k → ℝ) :
    aveT e g β (rankTag e f h) = tagEntry e g β f h := by
  rw [tagEntry,ipT,transpose_mul,mark_tr,tagFlat_tr,Matrix.mul_assoc,
    ← Matrix.mul_assoc (tagFlat L e),tagFlat_mul,← Matrix.mul_assoc,rankTag]

theorem rank_apply (e : Slots N k) (f h : Config L k → ℝ) (X Y : Config L N) :
    rankTag e f h X Y = f (tags e X) * h (tags e Y) / volume L^k *
      (1 : Raw L (N-k)) (rest e X) (rest e Y) := by
  rw [rankTag,mark,mark,mul_diagonal,diagonal_mul,tagFlat,box_apply,flat_entry]
  ring

theorem aveT_sum {ι : Type} [Fintype ι] (e : Slots N k) (g β : ℝ)
    (a : ι → ℝ) (F : ι → Raw L N) :
    aveT e g β (∑ i, a i • F i) = ∑ i, a i * aveT e g β (F i) := by
  simp only [aveT,Finset.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,
    smul_eq_mul,sum_div,mul_div_assoc]

theorem gen_same (σ : Perm k) (X Y : Config L k) :
    pathGen L k 0 (X ∘ σ) (Y ∘ σ) = pathGen L k 0 X Y := by
  have h : (fun Z : Config L k => (Pi.single (Y ∘ σ) 1 : Config L k → ℝ) (Z ∘ σ)) = Pi.single Y 1 := by
    funext Z
    simp only [Pi.single_apply,show Z ∘ σ = Y ∘ σ ↔ Z = Y from (rename σ).injective.eq_iff]
  have hh := gen_perm 0 σ (Pi.single (Y ∘ σ) 1) X
  simpa only [h,mulVec_single_one,col,transpose_apply] using hh

namespace Spectrum
variable (s : Spectrum L k) (e : Slots N k) (σ : Perm k) (g β : ℝ)

theorem complete (U V : Config L k) :
    ∑ i, s.phi i U * s.phi i V / volume L^k = (1 : Raw L k) U V := by
  simp only [s.phi_pair]
  have he : s.U * s.Uᵀ = 1 := mul_eq_one_comm.mp s.orth
  exact congrFun (congrFun he U) V

theorem tag_sum :
    ∑ i, tagEntry e g β (s.phi i) (s.shiftBy σ i) =
      twist e σ (tagT L e g β) / sectorZ L N g β := by
  let F := fun i => rankTag e (s.phi i) (s.shiftBy σ i)
  have h (X Y : Config L N) : (∑ i, F i) X Y = if X = Y ∘ joined e σ 1 then 1 else 0 := by
    obtain ⟨⟨U,V⟩,rfl⟩ := (assemble L e).surjective Y
    rw [joined_asm,Matrix.sum_apply]
    simp only [← both_eq e X (assemble L e (U ∘ σ,V ∘ (1 : Perm (N-k)))),tags_asm,rest_asm]
    simp only [F,rank_apply,shiftBy,tags_asm,rest_asm,← sum_mul,s.complete,Matrix.one_apply,
      ite_mul,one_mul,zero_mul,← ite_and]
    rfl
  have ht := aveT_sum e g β (fun _ : Config L k => 1) F
  simp only [one_smul,one_mul,F,rank_entry] at ht
  rw [← ht,aveT]
  change (tagT L e g β * ∑ i, F i).trace / _ = _
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,h,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,twist]

theorem tag_moment :
    ∑ i, s.E i * tagEntry e g β (s.shiftBy σ i) (s.shiftBy σ i) =
      aveT e g β (tagK L e) := by
  let F := fun i => rankTag e (s.shiftBy σ i) (s.shiftBy σ i)
  have h : (∑ i, s.E i • F i) = tagK L e := by
    ext X Y
    rw [tagK,box_apply,← gen_same σ,s.diag,Matrix.mul_apply,Matrix.sum_apply]
    simp only [F,Matrix.smul_apply,smul_eq_mul,rank_apply,shiftBy,s.phi_pair,
      mul_diagonal,transpose_apply,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [← h,aveT_sum]
  simp only [F,rank_entry]

theorem free_sum :
    ∑ i, weight (s.E i) β * meanPair (s.phi i) (s.shiftBy σ i) = mass L 0 β σ := by
  rw [mass_eq,paths,thermal_form s.orth s.diag]
  simp only [meanPair,shiftBy,sum_div,s.phi_pair,mul_sum,Matrix.mul_apply,
    transpose_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Spectrum

end Dilute
