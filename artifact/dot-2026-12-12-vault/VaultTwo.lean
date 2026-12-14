import VaultWindow
import WideHorizon
import RankedSeven

/-!
# A local balanced clock for arbitrary two-lane words

For drift (2,−2), the per-lane gauge is minus half the horizon
times the lane parity. The compressed clock therefore transports
exactly the balanced lag used by WideHorizon, even when P > H.
Only selected phases and edges internal to that selection are used.
-/
namespace LangtonsAnt.RankPorts.Vault
open TwoCellDiagonal

private theorem horizontal_clock (r : Nat → Bool) (i : Nat) :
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

def twinLift (i : Nat) := Drift.lift (2,-2) (wordPos r i)

def twinGauge (i : Nat) := -(H.half * ((wordPos r i).1 % 2))

def twin := w.clock H.ticks (twinLift r) (twinGauge H r)

theorem twin_small (ht : w.Fits H.ticks) (hl : w.live.length ≤ 76) (i : Nat) :
    Small (w.twin H r i) := by
  apply w.small ht H.fits hl
  have := H.fits
  have he : (wordPos r i).1 % 2 = 0 ∨ (wordPos r i).1 % 2 = 1 := by omega
  rcases he with h|h <;> simp [twinGauge,WideHorizon.half,h] <;> omega

theorem twin_step (hd : wordDrift w.period r = (2,-2)) {i : Nat}
    (hi : i ∈ w.live) (hj : Drift.succ w.period i ∈ w.live) :
    w.twin H r (Drift.succ w.period i) = w.twin H r i +
      (1 - H.half * WideHorizon.dx (outDir r i)) := by
  let x := (wordPos r i).1
  let y := (wordPos r (w.next i)).1
  let d := y/2 + w.wrap i - x/2
  let e := WideHorizon.dx (outDir r i)
  have hp := (w.mem.mp hi).1
  have he : (wordPos r (i+1)).1 = x + e := by
    have hx : wordPos r (i+1) = move (wordPos r i) (outDir r i) := rfl
    rw [hx];unfold x e
    cases outDir r i <;> simp [move,WideHorizon.dx] <;> omega
  have ht : y+2*w.wrap i = x+e := by
    by_cases h : i+1 < w.period
    · have hn : w.next i = i+1 := Nat.mod_eq_of_lt h
      unfold y wrap;rw [hn,ite_eq_right (by omega : i+1 ≠ w.period)];omega
    · have hn : w.next i = 0 := by
        rw [next,show i+1=w.period by omega,Nat.mod_self]
      have hd' : wordPos r (i+1) = (2,-2) := (show i+1=w.period by omega).symm ▸ hd
      rw [hd'] at he
      have h0 : wordPos r 0 = (0,0) := rfl
      unfold y wrap
      rw [hn,h0,ite_eq_left (by omega : i+1 = w.period)]
      omega
  have hb : -1 ≤ e ∧ e ≤ 1 := by unfold e; cases outDir r i <;> decide
  have hq : twinLift r (w.next i) + w.wrap i = twinLift r i + d := by
    change y/2 + w.wrap i = x/2 + d
    unfold d;omega
  have hc : -1 ≤ d ∧ d ≤ 1 := by unfold d;omega
  have ha := w.step H.ticks (twinLift r) (twinGauge H r) hi hj hq hc
  change w.clock H.ticks (twinLift r) (twinGauge H r) (w.next i) =
    w.clock H.ticks (twinLift r) (twinGauge H r) i + (1 - H.half * e)
  rw [ha]
  have hf : e = 2*d+(y%2-x%2) := by unfold d;omega
  have hh : H.half * 2 = (H.ticks : Int) := by have := H.multiple;unfold WideHorizon.half;omega
  change _ + (1 - (H.ticks : Int)*d + (-(H.half*(y%2)) - -(H.half*(x%2)))) = _
  rw [hf,Int.mul_add,← Int.mul_assoc,hh,Int.mul_sub H.half (y%2) (x%2)]
  omega

theorem twin_gap (ht : w.Fits H.ticks) (hw : ConsistentWord w.period r)
    (hd : wordDrift w.period r = (2,-2)) {t : Int} {b : Bool} {i j : Nat}
    (hi : i ∈ w.live) (hj : j ∈ w.live)
    (hci : i ∈ classPhases2 w.period r t b) (hcj : j ∈ classPhases2 w.period r t b)
    (hr : Drift.stableRank w.period r i < Drift.stableRank w.period r j) :
    w.twin H r i + 4 ≤ w.twin H r j := by
  obtain ⟨hi',hi''⟩ := Drift.mem_classPhases.mp hci
  obtain ⟨hj',hj''⟩ := Drift.mem_classPhases.mp hcj
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt hd drift_two_negTwo_ne_zero
    hi' hj' (hi''.trans hj''.symm)).mp hr
  have xi := horizontal_clock r i
  have xj := horizontal_clock r j
  obtain ⟨_, hti, hri⟩ := mem_classPhases2.mp hci
  obtain ⟨_, htj, hrj⟩ := mem_classPhases2.mp hcj
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  have he : (wordPos r i).1%2 = (wordPos r j).1%2 := by
    cases b
    · rw [lane_eq_false_iff] at hri hrj;omega
    · simp only [lane,decide_eq_true_eq] at hri hrj;omega
  have hg : twinGauge H r i = twinGauge H r j := by unfold twinGauge;rw [he]
  apply w.gap ht _ _ hi hj hg
  change (i : Int) - w.period * twinLift r i < j - (w.period : Int) * twinLift r j at hlt
  have hp := period_mod_four_eq_zero hw hd
  have align (n : Int) : ((w.period : Int)*n)%4 = 0 := by
    rw [Int.mul_emod,show (w.period : Int)%4 = 0 by omega,Int.zero_mul];rfl
  have := align (twinLift r i)
  have := align (twinLift r j)
  omega

end Window
end LangtonsAnt.RankPorts.Vault

