import Paired144Replay
import Shared27Data
open LangtonsAnt.RankPorts Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def pathText (xs : List Nat) := String.intercalate "," (xs.map toString)

partial def dump (q : ChartWork.Spec) (path : List Nat) : Nat → Cursor → IO Unit
  | 0,_ => throw <| IO.userError s!"unexpected complete survivor: {pathText path}"
  | n+1,c => do
    let mut sizes := []
    for (z,i) in (q.options c).zipIdx do
      sizes := (raw (two z.1 z.2)).length :: sizes
      if let some next := q.jump c z then
        if !q.admit next then throw <| IO.userError s!"uncovered valid prefix: {pathText (path++[i])}"
        dump q (path++[i]) n next
    IO.println s!"T {pathText path};{pathText sizes.reverse}"

def main : IO Unit := do
  let t := Shared27.data
  for (q,n,i) in [
      (Paired144Replay.chart t true,11,0),
      (Paired144Replay.chart t false,11,1),
      (Paired144CutBudget.plan t 14 true,13,2),
      (Paired144CutBudget.plan t 14 false,12,3),
      (Paired144CutBudget.plan t 16 true,13,4),
      (Paired144CutBudget.plan t 18 true,11,5)] do
    dump q [i] n start
