module

public import Gas.Marked
public import Gas.Smooth

/-!
# Expected number of cycles from the one-step comparison
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {F G : Shape → ℝ} {A δ : ℝ} {a b : ℕ}

theorem total_marked (N : ℕ) (F : Shape → ℝ) :
    (∑ j ∈ Icc 1 N, E N (fun M => marked j M * F M)) = N * E N F := by
  rw [← E_sum,← E_scale]
  exact E_congr fun M hm => by rw [← sum_mul,marked_amount hm N le_rfl]

theorem first_length (N : ℕ) (F : Shape → ℝ) :
    (∑ j ∈ Icc 1 N, E (N-j) (fun M => F (j ::ₘ M))) = N * E N F := by
  rw [← total_marked]
  exact sum_congr rfl fun j hj => (marked_insert (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 F).symm

theorem upper_lengths (hF : ∀ M, 0 ≤ F M) (a N : ℕ) :
    (∑ b ∈ Icc 1 (N-a), E N (fun M => marked (a+b) M * F M)) ≤ N * E N F := by
  have hh : (Icc 1 (N-a)).image (a+·) ⊆ Icc 1 N := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    rw [mem_Icc] at hb ⊢;omega
  rw [← total_marked]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh (fun j _ _ =>
    sum_nonneg fun M _ => mul_nonneg (weight_nn _) (mul_nonneg (marked_nn _ _) (hF _))))
  rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]

namespace Smooth

variable (s : Smooth N F G A δ)
include s

theorem pos : 0 < A := zero_lt_one.trans_le s.one

theorem joined (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ N) :
    E (N-a-b) (fun M => F (a ::ₘ b ::ₘ M) - G (a ::ₘ b ::ₘ M)) ≤
      A * E N (fun M => marked (a+b) M * F M) := by
  rw [marked_insert (by omega : 0 < a+b) hab,← Nat.sub_sub,← E_scale]
  apply E_mono
  intro M hM
  apply sub_le_iff_le_add.mpr
  apply s.join
  have h := class_cons ha (class_cons hb hM)
  rwa [show a+(b+(N-a-b))=N by omega] at h

theorem marked_small (ha : 0 < a) (hab : a+a ≤ N) :
    E N (fun M => marked a M * F M) ≤ 2*A + N*δ := by
  have h1 := sum_le_sum (s := Icc 1 (N-a)) fun b hb =>
    s.joined ha (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2;omega)
  rw [← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (upper_lengths s.nn a N) s.pos.le)
  rw [s.norm,mul_one,first_length (N-a) (fun M => F (a ::ₘ M) - G (a ::ₘ M)),
    ← marked_insert ha (by omega : a ≤ N) (fun M => F M-G M),Nat.cast_sub (by omega : a ≤ N)] at h2
  simp only [mul_sub,E_sub] at h2
  have h3 : E N (fun M => marked a M * G M) ≤ N*δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.small (Nat.cast_nonneg _))
    rw [← E_scale]
    exact E_mono fun M hm => mul_le_mul_of_nonneg_right (marked_le hm a) (s.bad _)
  have hl : (a:ℝ)+a ≤ N := by exact_mod_cast hab
  have hn : (0:ℝ) < a := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)-a by linarith)
  linarith only [h2,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (N:ℝ)-a by linarith),
    mul_le_mul_of_nonneg_right hl s.pos.le]

end Smooth

end Dilute
