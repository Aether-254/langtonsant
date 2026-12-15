import VaultBudget
import TwinProjection

/-! # Lean two-lane transport without an extra clock reserve -/
namespace LangtonsAnt.RankPorts.Vault
open TwoCellDiagonal

theorem Wall.ant_covered (w : Wall) {r : Nat → Bool} {v : Point}
    (h : inDir r w.period=.north)
    (hd : wordDrift w.period r=v) (hv : v≠(0,0))
    (hdp : 0<w.depth) {H : Nat} (ht : w.window.Covered H) (hh : H≤148)
    (g : Nat → Int) {i : Nat} (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.window.clock H (fun j => Drift.lift v (wordPos r j)) g i ∧
    w.window.clock H (fun j => Drift.lift v (wordPos r j)) g i ≤ 6000 := by
  have he := w.height_of_budget (w.ant_partner h v) (w.lift_cycle hd hv) hdp ht i
  exact w.window.small_covered ht hh _ _ (by omega) hg

theorem horizontal_mod (r : Nat → Bool) (i : Nat) :
    (2 * (wordPos r i).1 -
      (if (inDir r i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos r i) (turn (r i) (inDir r i))).1 -
      (if (turn (r i) (inDir r i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir r i <;> cases hc : r i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega


namespace Window
variable (w : Window) (H : WideHorizon) (r : Nat → Bool)


theorem twin_covered_gap (ht : w.Covered H.ticks) (hw : ConsistentWord w.period r)
    (hd : wordDrift w.period r = (2,-2)) {t : Int} {b : Bool} {i j : Nat}
    (hi : i ∈ w.live) (hj : j ∈ w.live)
    (hci : i ∈ classPhases2 w.period r t b) (hcj : j ∈ classPhases2 w.period r t b)
    (hr : Drift.stableRank w.period r i < Drift.stableRank w.period r j) :
    w.twin H r i + 4 ≤ w.twin H r j := by
  obtain ⟨hi',hi''⟩ := Drift.mem_classPhases.mp hci
  obtain ⟨hj',hj''⟩ := Drift.mem_classPhases.mp hcj
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt hd drift_two_negTwo_ne_zero
    hi' hj' (hi''.trans hj''.symm)).mp hr
  have xi := horizontal_mod r i
  have xj := horizontal_mod r j
  obtain ⟨_, hti, hri⟩ := mem_classPhases2.mp hci
  obtain ⟨_, htj, hrj⟩ := mem_classPhases2.mp hcj
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  have he : (wordPos r i).1%2 = (wordPos r j).1%2 := by
    cases b
    · rw [lane_eq_false_iff] at hri hrj;omega
    · simp only [lane,decide_eq_true_eq] at hri hrj;omega
  have hg : twinGauge H r i = twinGauge H r j := by unfold twinGauge;rw [he]
  apply w.covered_gap ht _ _ hi hj hg
  change (i : Int) - w.period * twinLift r i < j - (w.period : Int) * twinLift r j at hlt
  have hp := period_mod_four_eq_zero hw hd
  have align (n : Int) : ((w.period : Int)*n)%4 = 0 := by
    rw [Int.mul_emod,show (w.period : Int)%4 = 0 by omega,Int.zero_mul];rfl
  have := align (twinLift r i)
  have := align (twinLift r j)
  omega

end Window
end LangtonsAnt.RankPorts.Vault

namespace LangtonsAnt.RankPorts.TwinWall.Word
open Vault
variable (w : Word)

def Taut := w.window.Covered w.horizon.ticks ∧ ∀ i, Small (w.balanced i)

theorem taut_of_covered (hd : 0<w.depth) (ht : w.window.Covered w.horizon.ticks) :
    w.Taut := by
  refine ⟨ht,?_⟩
  intro i
  apply w.wall.ant_covered w.ok.1 w.drift (by decide) hd ht w.horizon.fits
    (Window.twinGauge w.horizon w.read)
  have := w.horizon.fits
  have he : (wordPos w.read i).1%2=0 ∨ (wordPos w.read i).1%2=1 := by omega
  rcases he with h|h <;> simp [Window.twinGauge,WideHorizon.half,h] <;> omega

theorem taut_iff (hd : 0<w.depth) :
    w.Taut ↔ 2*(w.mass w.side w.depth+w.cross w.side (w.depth-1)) ≤ w.horizon.ticks := by
  have he : w.window.Covered w.horizon.ticks ↔
      2*(w.mass w.side w.depth+w.cross w.side (w.depth-1)) ≤ w.horizon.ticks := by
    rw [window,w.wall.exact_budget hd]
    change 2*(w.wall.charge w.depth+w.window.exits) ≤ w.horizon.ticks ↔ _
    rw [w.local_charge,w.last_cross hd]
  exact ⟨fun h => he.mp h.1,fun h => w.taut_of_covered hd (he.mpr h)⟩

theorem Projectable.taut {w : Word} (ht : w.Projectable) : w.Taut := by
  refine ⟨?_,ht.2⟩
  rw [Window.covered_iff]
  have h := ht.1
  unfold Window.Fits at *
  omega

end LangtonsAnt.RankPorts.TwinWall.Word
