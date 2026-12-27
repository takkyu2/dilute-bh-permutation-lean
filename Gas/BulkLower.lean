module

public import Gas.LocalRows
public import Gas.DemandSize

/-!
# Lower bound on the localized occupation in a repulsive test field
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {g β h D : ℝ}

namespace Bulk
variable (a : Bulk L N g β h D)
include a


theorem sh_pos : 0 < smoothing h D := sq_pos_of_pos (div_pos a.hp (pow_pos a.d0 24))

theorem width : 1 ≤ D^60*h ∧ D^60*h ≤ side L :=
  ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.d1) (a.d1.trans a.h1),a.wide (by decide)⟩

theorem smooth_peak (x : Site L) : walk L (smoothing h D) x x ≤ D^73/h^3 := by
  have hd := a.d0
  have hh := a.hp
  have h1 := div_le_self hh.le (one_le_pow₀ (n:=24) a.d1)
  apply (heat_peak L (div_pos hh (by positivity)) (h1.trans a.fits) le_rfl x x).trans
  field_simp
  linarith only [a.big]

theorem smooth_total {t : ℝ} (ht : smoothing h D/2 ≤ t) :
    total (lap L) t ≤ D^73 * volume L / h^3 := by
  have hd := a.d0
  have hh := a.hp
  have hv := volume_pos L
  have hr : h^3 ≤ volume L := by rw [vol]; exact pow_le_pow_left₀ hh.le a.fits _
  have he : (h/(2*D^24))^2 ≤ t := by
    apply le_trans _ ht
    unfold smoothing
    field_simp
    norm_num
  apply (walk_total L (by positivity) he).trans
  field_simp
  linarith only [hr,hv,mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^72*volume L),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=72) a.d1) hv.le]

theorem smooth_trace :
    (walk L (smoothing h D)).trace ≤ D^73 * volume L / h^3 :=
  a.smooth_total (half_le_self a.sh_pos.le)

theorem smooth_energy {w : Landscape L} (hw : Weak (g*rho L N) w) :
    blockSum (walk L (smoothing h D)) (fun x y => oneSite w x y) ≤
      D^124*volume L/h^3 * (g*rho L N) := by
  have hd := a.d0
  have hh := a.hp
  have ht := a.sh_pos
  have hv := volume_pos L
  have he := walk_energy w (fun x => (abs_le.mp (hw x)).2) ht
  apply (he.trans (add_le_add
    (div_le_div_of_nonneg_right (a.smooth_total le_rfl) ht.le)
    (mul_le_mul_of_nonneg_left a.smooth_trace a.u0.le))).trans
  rw [show g*rho L N = 1/h^2 from (eq_div_iff (by positivity)).mpr
    ((mul_comm _ _).trans a.identity)]
  unfold smoothing
  field_simp
  linarith only [a.grow (by decide : 48 ≤ 50),one_le_pow₀ (n:=50) a.d1,
    mul_le_mul_of_nonneg_right a.big (by positivity : 0 ≤ D^50)]

theorem local_bound {w : Landscape L} (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, w x ≤ (g*rho L N)/D^10) (c : Site L) :
    rho L N/D^450 ≤ localMean N g β w (walk L ((D^60*h)^2) c) := by
  have hd := a.d0
  have hr := a.ρ
  have hg := a.coupling
  have hv := volume_pos L
  have hp := a.hp
  have hx : Weak (g*rho L N) w := fun x => by
    rw [abs_of_nonneg (hw x)]
    exact (hu x).trans (div_le_self a.u0.le (one_le_pow₀ a.d1))
  by_contra! hc
  obtain ⟨b,hb,hb'⟩ := a.small_row hx (walk_nonneg (sq_nonneg (D^60*h)) c) (walk_row _ _) hc.le
  cases N with
  | zero =>
    have hn := a.count
    simp at hn
  | succ N =>
    have hh := heat_demand hg.le a.warm (by positivity) (by positivity)
      hw hu hb a.sh_pos a.smooth_peak a.smooth_trace (by positivity)
      (a.smooth_energy hx) (by positivity) (a.positive_rate hw hx) a.width.1 a.width.2 c hb'
    have hu' : 1/h^2 = g*rho L (N+1) := by
      symm;exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans a.identity)
    have he' : 1/h^2/rho L (N+1) = g := by rw [hu',mul_div_cancel_right₀ _ hr.ne']
    have he := demand_impossible a.big hp hv hr hc.le
    dsimp only at he hh
    rw [he',hu',rho_volume] at he
    exact (not_lt_of_ge hh) he

end Bulk

end Dilute
