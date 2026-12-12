import TenClosure
import Std.Data.HashSet

/-!
Executable audit, not a kernel proof of the 1,851,015-state closure.
The state search uses `go_exact`'s reference transition, with unbounded
binary masks. Every launch is checked again against the final closed set.
-/
namespace LangtonsAnt.WidthTen

def westEntryHeights : List Int := [2, 4, 6, 8, 10]

structure SearchCounts where
  wall : Nat := 0
  west : Nat := 0
  seed : Nat := 0
  timeout : Nat := 0
  deriving Inhabited, Repr

def explore (fuel : Nat) : IO (Std.HashSet Nat × SearchCounts) := do
  let mut visited : Std.HashSet Nat := (Std.HashSet.emptyWithCapacity 2000000).insert 0
  let mut front := #[0]
  let mut counts : SearchCounts := {}
  let mut round := 0
  while !front.isEmpty do
    let mut next := #[]
    for b in front do
      for y in westEntryHeights do
        match go fuel b 0 y .east with
        | .wall => counts := { counts with wall := counts.wall + 1 }
        | .seed => counts := { counts with seed := counts.seed + 1 }
        | .timeout => counts := { counts with timeout := counts.timeout + 1 }
        | .west a _ =>
          counts := { counts with west := counts.west + 1 }
          if !visited.contains a then
            visited := visited.insert a
            next := next.push a
    if round % 8 == 0 then
      IO.println s!"depth {round} frontier {front.size} visited {visited.size}"
    front := next
    round := round + 1
  pure (visited, counts)

def independentAudit (fuel : Nat) (seen : Std.HashSet Nat) : Bool :=
  seen.contains 0 && seen.toList.all (fun b => westEntryHeights.all (fun y =>
    match go fuel b 0 y .east with
    | .wall | .seed => true
    | .timeout => false
    | .west a _ => seen.contains a))

def searchMain : IO Unit := do
  let (seen, counts) ← explore 435
  IO.println s!"closed candidates={seen.size}; outcomes={repr counts}"
  let ok := checkSet 435 seen
  IO.println s!"checkSet: {ok}"
  if !ok then throw (IO.userError "not a closed finite frontier")

end LangtonsAnt.WidthTen

def main : IO Unit := LangtonsAnt.WidthTen.searchMain
