module

public import Gas.Accumulate

/-!
# Uniform approximation by a single long cycle in each short-profile class
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {K : ℕ} {M U V : Shape} {F G : Shape → ℝ} {A δ : ℝ}

def short (K : ℕ) (M : Shape) := M.filter fun j => j ≤ K

def remainder (N : ℕ) (V : Shape) :=
  if V.sum = N then V else (N - V.sum) ::ₘ V

theorem short_le (K : ℕ) (M : Shape) : short K M ≤ M := Multiset.filter_le _ _

theorem decomposed (K : ℕ) (M : Shape) :
    M = short K M ∨ ∃ b U, M = b ::ₘ (U + short K M) ∧ K < b ∧ ∀ i ∈ U, K < i ∧ i ≤ b := by
  let W := M.filter fun j => ¬ j ≤ K
  have he : M = W + short K M := by
    rw [add_comm];exact (Multiset.filter_add_not _ _).symm
  by_cases hw : W = 0
  · rw [hw,zero_add] at he;exact Or.inl he
  have hn : W.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hw
    exact ⟨i,Multiset.mem_toFinset.mpr hi⟩
  let b := W.toFinset.max' hn
  have hb : b ∈ W := Multiset.mem_toFinset.mp (max'_mem _ _)
  right
  refine ⟨b,W.erase b,?_,lt_of_not_ge (Multiset.mem_filter.mp hb).2,?_⟩
  · rw [← Multiset.cons_add,Multiset.cons_erase hb];exact he
  intro i hi
  have he := Multiset.mem_of_mem_erase hi
  exact ⟨lt_of_not_ge (Multiset.mem_filter.mp he).2,
    le_max' _ _ (Multiset.mem_toFinset.mpr he)⟩

def debit (N K : ℕ) (F G : Shape → ℝ) (A : ℝ) (M : Shape) :=
  16*A*debt K M*F M + 16*A*N*bank N G M

namespace Smooth
variable (s : Smooth N F G A δ)
include s

theorem debit_nn (K : ℕ) (M : Shape) : 0 ≤ debit N K F G A M := by
  have := s.pos
  have := s.nn M
  have := bank_nn s.bad N M
  have := debt_nn K M
  unfold debit
  positivity

theorem targeted (h : M ∈ classes N) (ht : 16*A*debt K M ≤ 1) :
    |F (remainder N (short K M)) - F M| ≤ debit N K F G A M := by
  have hp := s.pos
  rcases decomposed K M with he | ⟨b,U,he,hb,hu⟩
  · rw [← he,remainder,ite_eq_left (mem_classes.mp h).2,sub_self,abs_zero]
    exact s.debit_nn _ _
  have hM : b ::ₘ (U + short K M) ∈ classes N := he ▸ h
  have hle : U + short K M ≤ M := (Multiset.le_cons_self _ b).trans_eq he.symm
  have hu' : U ≤ M := (le_add_of_nonneg_right (by simp : 0 ≤ short K M)).trans hle
  have hd := debt_le K hu'
  have hs : (short K M).sum + (b+U.sum) = N := by
    have ht' := (mem_classes.mp hM).2
    rw [Multiset.sum_cons,Multiset.sum_add] at ht';omega
  have htarget : remainder N (short K M) = (b+U.sum) ::ₘ short K M := by
    rw [remainder,ite_eq_right (by omega),show N-(short K M).sum=b+U.sum by omega]
  have ha := s.absorb hM hle hu ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ht)
  rw [← he] at ha
  rw [htarget,debit]
  have hc : (U.card:ℝ) ≤ N := Nat.cast_le.mpr
    ((Multiset.card_le_card hu').trans ((shape_size (mem_classes.mp h).1).trans_eq
      (mem_classes.mp h).2))
  have := s.nn M
  have := bank_nn s.bad N M
  exact ha.trans (by gcongr)

theorem debit_sum (hn : 0 < N) (K : ℕ) :
    E N (debit N K F G A) ≤
    16*A * (perCycle K * (2*A+N*δ) + 4/N) + 16*A*N*(N*δ) := by
  have := s.pos
  unfold debit
  simp only [mul_assoc (16*A) (debt _ _),E_add,E_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.avg_debt hn K) (by positivity))
    (mul_le_mul_of_nonneg_left ((bank_sum s.bad N).trans (mul_le_mul_of_nonneg_left
      s.small (Nat.cast_nonneg _))) (by positivity))

end Smooth

end Dilute
