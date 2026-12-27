module

public import Gas.HeatDemand

/-!
# Normalization of the packet inequality at a small local density
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology BH
namespace Dilute

variable {L N k : ℕ}

variable {G H D V r z : ℝ}

theorem demand_impossible (hd : 1000000 ≤ D) (hp : 0 < H) (hv : 0 < V)
    (hr : 0 < r) (hz : z ≤ r/D^450) :
    let n := r*V
    let R := D^60*H
    let u := 1/H^2
    let g := 1/H^2 / r
    let q := D^73/H^3
    let d := u/D^10
    let U := D^73*V/H^3
    let E := D^124*V/H^3*u
    let M := r/D^180
    let A := u*n/D^5
    (3/R^2+d)*(5/R^3)*n + 2*g*(5/R^3 * n * z) +
      (E*z + 2*g*(q * n * z) + U*(3*M/R^2)) < 1/(10000*R^3)*A := by
  intro n R u g q d U E M A
  have hd0 : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  have hg : 0 < g := by unfold g; positivity
  have hn : 0 < n := by unfold n; positivity
  have hR : 0 < R := by unfold R; positivity
  have hq : 0 < q := by unfold q; positivity
  have he : 0 < E := by unfold E u; positivity
  refine lt_of_le_of_lt (b := (3/R^2+d)*(5/R^3)*n + 2*g*(5/R^3*n*(r/D^450)) +
    (E*(r/D^450) + 2*g*(q*n*(r/D^450)) + U*(3*M/R^2))) ?_ ?_
  · gcongr

  let K := V*r/(H^5*D^190)
  have h1 : (3/R^2+d)*(5/R^3)*n ≤ 20*K := by
    unfold K d u R n
    field_simp
    linarith only [one_le_pow₀ (n:=110) hd1]
  have h2 : 2*g*(5/R^3*n*(r/D^450)) ≤ K := by
    unfold K g R n
    field_simp
    linarith only [le_self_pow₀ hd1 (by decide : 440 ≠ 0),hd]
  have h3 : E*(r/D^450) ≤ K := by
    unfold K E u
    field_simp
    exact one_le_pow₀ hd1
  have h4 : 2*g*(q*n*(r/D^450)) ≤ K := by
    unfold K g q n
    field_simp
    linarith only [le_self_pow₀ hd1 (by decide : 187 ≠ 0),hd]
  have h5 : U*(3*M/R^2) ≤ K := by
    unfold K U M R
    field_simp
    linarith only [le_self_pow₀ hd1 (by decide : 37 ≠ 0),hd]
  have h6 : 24*K < 1/(10000*R^3)*A := by
    unfold K A u R n
    field_simp
    linarith only [le_self_pow₀ hd1 (by decide : 5 ≠ 0),hd]
  linarith only [h1,h2,h3,h4,h5,h6]

end Dilute
