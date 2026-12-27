module

public import Gas.B13
public import Gas.UniformGap
public import Gas.PDsupport
public import Gas.Pair

/-!
# Physical hypotheses without proof parameters
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

/-- Side length ℓ = L+3, hopping one, inverse temperature β. -/
def Diffusive (r : Run) : Prop :=
  Tendsto r.L atTop atTop ∧ Tendsto r.N atTop atTop ∧
  ∃ G A b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ n in atTop,
    0 ≤ r.g n ∧ r.g n ≤ G ∧ r.g n * r.N n / side (r.L n) ≤ A ∧
    (r.N n:ℝ) / side (r.L n)^3 ≤ ((2:ℕ):ℝ) ∧ b₀ ≤ r.ratio n

theorem Diffusive.parameters {r : Run} (h : Diffusive r) : ∃ D, Dilution r D := by
  obtain ⟨hL,hN,G,A,b,hb,hs⟩ := h
  let D := max (max 4096 G) (max A b⁻¹)
  have hd : 4096 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hg : G ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have ha : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht : b⁻¹ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hL,hN,?_,?_⟩
  · filter_upwards [hs] with n h
    obtain ⟨hp,hg',ha',_,ht'⟩ := h
    have ht'' := (le_div_iff₀ (pow_pos (side_pos _) 2)).mp ht'
    have hw : 0 < r.β n := (mul_pos hb (pow_pos (side_pos _) 2)).trans_le ht''
    exact ⟨hd,hp,hg'.trans hg,(div_le_iff₀ (side_pos _)).mp (ha'.trans ha),
      ((le_inv_mul_iff₀ hb).mpr ht'').trans (mul_le_mul_of_nonneg_right ht hw.le)⟩
  filter_upwards [hs] with n h
  rw [rho,vol];exact h.2.2.2.1

theorem nontrivial_examples (g : ℝ) (hg : 0 ≤ g) (b : ℝ) (hb : 0 < b) :
    let r : Run := ⟨id,fun n => n+3,fun _ => g,fun n => b*side n^2⟩
    Diffusive r ∧ AsRatio r (some b) := by
  let r : Run := ⟨id,fun n => n+3,fun _ => g,fun n => b*side n^2⟩
  have h (n : ℕ) : r.ratio n = b := mul_div_cancel_right₀ b (pow_pos (side_pos n) 2).ne'
  refine ⟨⟨tendsto_id,tendsto_atTop_mono (fun n => Nat.le_add_right n 3) tendsto_id,g,g,b,hb,
    Eventually.of_forall fun n => ⟨hg,le_rfl,?_,?_,(h n).ge⟩⟩,hb,?_⟩
  · change g * ((n+3:ℕ):ℝ) / side n ≤ g
    simpa [side] using (div_le_iff₀ (side_pos n)).mpr (le_refl (g*side n))
  · change ((n+3:ℕ):ℝ) / side n^3 ≤ 2
    have hn : 1 ≤ side n := by unfold side; linarith [Nat.cast_nonneg (α := ℝ) n]
    apply (div_le_iff₀ (pow_pos (side_pos n) 3)).mpr
    rw [show ((n+3:ℕ):ℝ) = side n by simp [side]]
    linarith [le_self_pow₀ hn (by decide : 3 ≠ 0)]
  exact tendsto_const_nhds.congr fun n => (h n).symm

end Dilute
