module

public import Gas.Regular

/-!
# Long-cycle smoothing in the exact canonical distribution
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : Segment L Ω} {H : ℝ} {D : Raw L N}

namespace Control

variable (a : Control S N H) (d : Tail D)
include d

theorem side_step (π : Perm N) (s : Switch N) :
    twisted (S.matrix N * D) (π*s.flip) ≤
      value H * twisted (S.matrix N * D) π + pinned S D (π*s.flip) a.excess := by
  have h := a.score_high d π s
  unfold score at h
  rw [pinned.sub] at h
  have hr := rpos a.hp
  have hg := zero_lt_one.trans_le (G_one a.hp)
  have ha : R H ≤ value H := by unfold value;nlinarith
  have he : pinned S D π (a.ratio s univ) ≤ value H * twisted (S.matrix N * D) π := by
    rw [← pinned.one,← pinned.scale]
    exact d.mono _ fun w => by rw [mul_one];exact (a.rat_bound _ _ _ _ _).trans ha
  rw [pinned.one] at h
  linarith only [h,he]

theorem regular {E : ℝ} (he : cut S D a.excess ≤ E)
    (hb : Central (fun π => pinned S D π a.excess)) :
    Regular (twisted (S.matrix N * D)) (fun π => pinned S D π a.excess) (value H) E where
  one := value_one a.hp
  positive π := d.mass_nn π S
  central := ((matrix_relabel S).mul d.relabel).central
  nn π := d.nonneg π a.nn
  invariant := hb
  small := he
  step := a.side_step d
  slope := a.both d hb

end Control

def slopeBound (B : ℝ) (m : ℕ) := Control.value (ceiling B m)

variable {g t β B : ℝ} {n : ℕ}

theorem tail_micro (L N : ℕ) (hg : 0 ≤ g) (ht : 0 ≤ t) (k : ℕ) :
    Tail (micro L N g t ^ k) :=
  ⟨uniformLabels.iterate (micro_relabel g t) _,((micro_sub hg ht).pow k).pos⟩

theorem Span.regular (a : Span L n t B) (r : Regime L N g β B)
    (h : Dominated (micro L N g t ^ (n+n+k)) g β) (m : ℕ) :
    ∃ b, Regular (twisted (micro L N g t ^ (n+n+k))) b (slopeBound B m)
      (totalMass L N g β * (lossFactor B / side L^m)) := by
  have d := tail_micro L N r.repulsive a.pos.le k
  have he := (a.control r m).regular d (a.cut_bad r h m) (pinned_central d
    (S := two L r.repulsive a.pos.le n) (bad_relabel r.repulsive a.pos.le B m))
  rw [two_matrix,← pow_add] at he
  exact ⟨_,he⟩

theorem Regime.fit (r : Regime L N g β B) : 2 * window L B ≤ β := by
  have hp := r.pos
  unfold window
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [r.time,mul_pos hp r.warm]

theorem Regime.regular (r : Regime L N g β B) (hl : 2*B^4 ≤ side L) (m : ℕ) :
    ∃ b, Regular (law L N g β) b (slopeBound B m) (lossFactor B / side L^m) := by
  let v := window L B
  have hv := window_pos L r.pos
  have h (π : Perm N) : Tendsto (fun n => twisted (approx L N g v β n) π) atTop
      (𝓝 (mass L g β π)) := by
    rw [mass_eq]
    exact tendsto_finsetSum univ fun X _ => approx_lim L N r.repulsive hv r.warm X (X ∘ π)
  have hb : ∀ᶠ n in atTop, ∃ b, Regular (twisted (approx L N g v β n)) b (slopeBound B m)
      (totalMass L N g β * (lossFactor B / side L^m)) := by
    filter_upwards [span_eventual r.big hl,approx_dom L N r.repulsive hv r.warm,
      eventually_gt_atTop 0] with n a hd hn
    have he : approx L N g v β n =
        micro L N g (clock v n) ^ (n+n+(steps v β n-(n+n))) := by
      rw [Nat.add_sub_of_le (steps_ge hv r.fit hn)];rfl
    rw [he] at hd ⊢
    exact a.regular r hd m
  obtain ⟨b,he⟩ := regular_limit h hb
  have hx := he.divide (norm_pos L N g β)
  rw [mul_div_cancel_left₀ _ (norm_pos L N g β).ne'] at hx
  exact ⟨_,hx⟩

end Dilute
