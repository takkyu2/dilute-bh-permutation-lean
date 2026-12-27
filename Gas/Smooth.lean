module

public import Gas.Coalesce
public import Gas.Smoothing

/-!
# Relative smoothness on integer partitions
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

structure Smooth (N : ℕ) (F G : Shape → ℝ) (A E₀ : ℝ) : Prop where
  one : 1 ≤ A
  nn : ∀ M, 0 ≤ F M
  bad : ∀ M, 0 ≤ G M
  norm : E N F = 1
  small : E N G ≤ E₀
  join : ∀ {M : Shape} {a b : ℕ}, a ::ₘ b ::ₘ M ∈ classes N →
    F (a ::ₘ b ::ₘ M) ≤ A*F ((a+b) ::ₘ M) + G (a ::ₘ b ::ₘ M)
  slope : ∀ {M : Shape} {a b : ℕ}, a ::ₘ b ::ₘ M ∈ classes N → a ≤ b →
    a * |F ((a+b) ::ₘ M)-F (a ::ₘ b ::ₘ M)| ≤ A*(F (a ::ₘ b ::ₘ M)+F ((a+b) ::ₘ M)) +
      a*A*(G (a ::ₘ b ::ₘ M)+G ((a+b) ::ₘ M))

variable {p z : Perm N → ℝ} {A E₀ : ℝ} {a b : ℕ} {M : Shape}

theorem Regular.join (r : Regular p z A E₀) (h : a ::ₘ b ::ₘ M ∈ classes N) (hab : a ≤ b) :
    density p (a ::ₘ b ::ₘ M) ≤ A*density p ((a+b) ::ₘ M) + density z (a ::ₘ b ::ₘ M) := by
  obtain ⟨π,hπ⟩ := representative h
  obtain ⟨J,-,i,hi⟩ := merge_exists hπ hab
  have he := r.step (π*(J i).flip) (J i)
  rw [mul_assoc,Switch.twice,mul_one] at he
  rw [← hπ,← hi,r.central.evaluate,r.central.evaluate,r.invariant.evaluate,mul_left_comm A,← mul_add]
  exact mul_le_mul_of_nonneg_left he (order_pos N).le

theorem Regular.smooth (r : Regular p z A E₀) (hp : ∑ π, p π = 1) :
    Smooth N (density p) (density z) A E₀ where
  one := r.one
  nn := density_nn r.positive
  bad := density_nn r.nn
  norm := r.central.total.trans hp
  small := r.invariant.total.le.trans r.small
  join {M a b} h := by
    rcases le_total a b with hab | hba
    · exact r.join h hab
    rw [Multiset.cons_swap,add_comm a b]
    rw [Multiset.cons_swap] at h
    exact r.join h hba
  slope {M a b} h hab := by
    obtain ⟨π,hπ⟩ := representative h
    obtain ⟨J,hj,i,hi⟩ := merge_exists hπ hab
    simp only [← hπ,← hi,r.central.evaluate,r.invariant.evaluate,← mul_sub,abs_mul,
      abs_of_pos (order_pos N)]
    linarith only [mul_le_mul_of_nonneg_left (r.slope hj i) (order_pos N).le]

variable {D g β : ℝ}

theorem Regime.smooth (r : Regime L N g β D) (hl : 2*D^4 ≤ side L) (m : ℕ) :
    ∃ G, Smooth N (Dilute.density (law L N g β)) G (slopeBound D m) (lossFactor D / side L^m) := by
  obtain ⟨b,hb⟩ := r.regular hl m
  exact ⟨_,hb.smooth (law_sum L N g β)⟩

end Dilute
