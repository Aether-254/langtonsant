import ChartWork
import DeepChart

open LangtonsAnt.RankPorts Packed ChartWork
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def key (xs : List Nat) : String := String.intercalate "," (xs.map toString)
def dumpSpec (q : Spec) (path : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError "unexpected survivor"
| n+1, c => do
  let opts := q.options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let m := raw (two z.1 z.2)
    sz := m.length :: sz
    match q.jump c z with
    | none => pure ()
    | some d =>
      if !q.admit d then throw <| IO.userError "chart missing surviving shape"
      dumpSpec q (path ++ [i]) n d
  IO.println s!"T {key path};{key sz.reverse}"

def main : IO Unit := dumpSpec (bottom WideChart.data) [1] 13 start
