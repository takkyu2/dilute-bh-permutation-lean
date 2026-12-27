module

public import Gas.Target

/-!
# A sign test on short profiles lifts comparison to all cycles
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {F G P Q U V : Shape → ℝ} {K : ℕ} {A δ x : ℝ}

def ShortBound (N K : ℕ) (F P : Shape → ℝ) (x : ℝ) : Prop :=
  ∀ f : Shape → ℝ, (∀ M, |f M| ≤ 1) →
    E N (fun M => f (short K M) * (F M-P M)) ≤ x

def retain (K : ℕ) (A : ℝ) (M : Shape) := if 16*A*debt K M ≤ 1 then (1:ℝ) else 0

def Fits (N K : ℕ) (A : ℝ) (F U G : Shape → ℝ) : Prop :=
  ∀ M ∈ classes N, |retain K A M * U (short K M) - F M| ≤ G M

theorem Smooth.fits (s : Smooth N F G A δ) (K : ℕ) :
    Fits N K A F (fun V => F (remainder N V)) (debit N K F G A) := by
  intro M hm
  unfold retain
  split_ifs with ht
  · rw [one_mul];exact s.targeted hm ht
  have := s.pos
  have := bank_nn s.bad N M
  rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (s.nn M),debit]
  exact (le_mul_of_one_le_left (s.nn _) (le_of_not_ge ht)).trans (le_add_of_nonneg_right
    (by positivity))

theorem fits_short (ha : 0 ≤ A) (h : ∀ M, 0 ≤ U M) : Fits N K A (fun M => U (short K M)) U
    (fun M => 16*A*(debt K M*U (short K M))) := by
  intro M hm
  dsimp only [retain]
  rw [← mul_assoc]
  split_ifs with ht
  · rw [one_mul,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (debt_nn _ _)) (h _)
  rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (h _)]
  exact le_mul_of_one_le_left (h _) (le_of_not_ge ht)

theorem sign_lift (h : Fits N K A F U G) (h' : Fits N K A P V Q)
    (he : ShortBound N K F P x) :
    E N (fun M => |F M - P M|) ≤ x + 2*(E N G + E N Q) := by
  let f (M : Shape) := if V M ≤ U M then (1:ℝ) else -1
  have hf : ∀ M, |f M| ≤ 1 := fun M => by unfold f;split <;> norm_num
  refine le_trans ?_ (add_le_add_left (he f hf) _)
  rw [← E_add,← E_scale,← E_add]
  apply E_mono
  intro M hm
  have hp : 0 ≤ retain K A M := by unfold retain;split <;> norm_num
  have h1 := abs_le.mp (h M hm)
  have h2 := abs_le.mp (h' M hm)
  rw [abs_le]
  unfold f
  split_ifs with hl
  · have h3 := mul_le_mul_of_nonneg_left hl hp
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3]
  have h3 := mul_le_mul_of_nonneg_left (le_of_not_ge hl) hp
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3]

def expense (N K : ℕ) (A δ : ℝ) :=
  16*A * (perCycle K * (2*A+N*δ) + 4/N) + 16*A*N*(N*δ)

theorem full_bound (hn : 0 < N) (s : Smooth N F G A δ)
    (t : Smooth N P Q A δ) (he : ShortBound N K F P x) :
    E N (fun M => |F M - P M|) ≤ x + 4 * expense N K A δ := by
  refine (sign_lift (s.fits K) (t.fits K) he).trans ?_
  unfold expense
  linarith only [s.debit_sum hn K,t.debit_sum hn K]

end Dilute
