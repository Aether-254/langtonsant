import ProfileAdmit
import RootExamples

/-!
# Nine short witness paths for the nonzero grade thresholds

These are simply lists of initially black points. The proofs replay the
ant itself, not the search procedure used to choose the witnesses.
-/

namespace LangtonsAnt.RangePower.Root.Profile

private def base : List Point := [(-1,0),(-1,-1),(1,1),(0,1),(2,-1),(2,0)]
private def sevenCells := base ++ [(1,-2),(0,-2)]
private def cells8 := sevenCells ++ [(-1,-3)]
private def cells12 := cells8 ++ [(-2,1),(-2,0),(0,2),(-1,2),(1,2),(2,2),(2,1)]
private def cells15 : List Point :=
  [(-1,0),(-1,-1),(1,1),(0,1),(2,-1),(3,0),(4,1),(4,2),(3,3),(2,3),
   (1,2),(2,1),(0,-3),(-1,-3),(-2,1),(-1,2),(1,3)]

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem four : Admits 4 2520 :=
  admitted [(-1,-1)] 13 (by decide +kernel)

theorem five : Admits 5 3150 :=
  admitted base 21 (by decide +kernel)

theorem seven : Admits 7 4032 :=
  admitted sevenCells 37 (by decide +kernel)

theorem eight : Admits 8 4320 :=
  admitted cells8 49 (by decide +kernel)

theorem nine : Admits 9 4725 :=
  admitted (cells8 ++ [(-1,2),(0,2)]) 61 (by decide +kernel)

theorem ten : Admits 10 5040 :=
  admitted tenCells 65 (by decide +kernel)

theorem twelve : Admits 12 5320 :=
  admitted cells12 89 (by decide +kernel)

theorem thirteen : Admits 13 5460 :=
  admitted (cells12 ++ [(-3,0),(-3,-1),(-2,-2)]) 105 (by decide +kernel)

theorem fifteen : Admits 15 5670 :=
  admitted cells15 117 (by decide +kernel)

theorem samples {j : Nat} (hj : j ≤ 15) : Admits j (grade j) := by
  unfold grade
  split
  · exact one.mono (by omega)
  split
  · exact four.mono (by omega)
  split
  · exact five.mono (by omega)
  split
  · exact seven.mono (by omega)
  split
  · exact eight.mono (by omega)
  split
  · exact nine.mono (by omega)
  split
  · exact ten.mono (by omega)
  split
  · exact twelve.mono (by omega)
  split
  · exact thirteen.mono (by omega)
  · exact fifteen.mono hj

end LangtonsAnt.RangePower.Root.Profile
