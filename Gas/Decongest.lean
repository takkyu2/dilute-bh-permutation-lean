module

public import Gas.Crowding

/-!
# Only a small fraction of endpoints can lie in crowded microscopic balls
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {D : ℝ}

namespace Trial
variable (z : Trial D)

variable {A K J ε : ℝ}

def thin (A K J ε : ℝ) (w : z.Paths) :=
  ∀ b c, ((z.excess (z.tips b w) K J A c).card:ℝ) ≤ ε*z.loadB

theorem decongest (hd : 0 < D) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ K ≥ (2:ℝ), ∃ J > (0:ℝ), Typical (D:=D) (fun z => z.thin A K J ε) := by
  obtain ⟨M,hM,r,hr,he⟩ := sparse_set hd (A+1) hε
  obtain ⟨C,hC,h1⟩ := tip_upper hd (show 1 ≤ A+2 by linarith) false
  obtain ⟨B,hB,h2⟩ := tip_upper hd (show 1 ≤ A+2 by linarith) true
  have ha := zero_lt_one.trans_le hA
  let K := 2+4000*A^3/r
  have hk : 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk0 : 0 < K := by linarith
  let J := 16000*(C+B)*27*K/M
  have hj : 0 < J := by unfold J;positivity
  refine ⟨K,hk,J,hj,?_⟩
  have hc : 16000*(C+B)*27*K/J ≤ M := by unfold J; field_simp; exact le_rfl
  have hm : 2000*A^3/K ≤ r/2 := by
    rw [div_le_iff₀ hk0]
    unfold K
    field_simp
    nlinarith
  have hb (b : Bool) : Typical (D:=D) (fun z w => ∀ c,
      ((census ((A+2)*z.h) c (z.tips b w)).card:ℝ) ≤ (C+B)*z.loadB →
      ((z.excess (z.tips b w) K J A c).card:ℝ) ≤ ε*z.loadB) := by
    apply Typical.allSites (half_pos hr)
    filter_upwards [he,spacing_cap hk (D:=D)] with z hz hl c
    exact z.crowd_point hA hk hl hj hc hm b c (hz c b)
  apply ((h1.and h2).and ((hb false).and (hb true))).mono
  intro z w h b c
  cases b
  · exact h.2.1 c ((h.1.1 c).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) z.Jpos.le))
  exact h.2.2 c ((h.1.2 c).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) z.Jpos.le))

end Trial

end Dilute
