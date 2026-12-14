import ReadTimes

/-!
# A nine-change snapshot with a twenty-five-step lower bound

The decoder uses only the nine changed sites. In particular its input
does not include the ant's final heading or position. The separate
reachability check is just to make the example nonvacuous.
-/
namespace LangtonsAnt.ReadClock.Example
open BoardTrace

def marks : List Point :=
  [(1,0),(1,-1),(-1,1),(0,1),(-1,-1),(-2,-1),(-2,0),(-3,-2),(-3,-1)]

def target (p : Point) : Bool := decide (p ∈ marks)

set_option maxHeartbeats 2000000 in
theorem decoded :
    marks.length = 9 ∧ elapsed blank target marks = 9 ∧
    localReading blank target marks (-1,-1) = 3 ∧
    localReading blank target marks (-2,-1) = 3 ∧
    debt blank target marks marks = 13 ∧
    lowerTime blank target marks marks = 25 := by
  decide +kernel

theorem requires (n : Nat) (h : (run blank n).board = target) : 25 ≤ n := by
  have hc : Covers blank.board (run blank n).board marks := by
    intro p hp
    rw [h] at hp
    simpa [blank,target] using hp
  have hd : marks.Nodup := by decide
  have hh := (lowerTime_run blank n hd hc hd).1
  rwa [h,decoded.2.2.2.2.2] at hh

private def tested : List Point := [(0,0),(0,-1),(-1,0),(-2,-2)] ++ marks

private theorem away (s : State) (p : Point) (n : Nat)
    (h : ∀ t < n, (run s t).pos ≠ p) : (run s n).board p = s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change flip (run s n).board (run s n).pos p = _
    rw [flip_other _ (Ne.symm (h n (by omega)))]
    exact ih (fun t ht => h t (by omega))

set_option maxHeartbeats 3000000 in
theorem reached : (run blank 25).board = target := by
  have htest : ∀ p ∈ tested, (run blank 25).board p = target p := by decide +kernel
  have hpath : ∀ i ∈ List.range 25, (run blank i).pos ∈ tested := by decide +kernel
  funext p
  by_cases hp : p ∈ tested
  · exact htest p hp
  · have hh : p ∉ marks := fun h => hp (by simp [tested,h])
    rw [away blank p 25 (fun t ht he => hp (he ▸ hpath t (List.mem_range.mpr ht)))]
    simp [target,blank,hh]

end LangtonsAnt.ReadClock.Example
