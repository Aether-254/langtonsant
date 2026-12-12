import WideChart

open LangtonsAnt.RankPorts Packed WideChart
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def hexKey (xs : List Nat) : String := String.intercalate "," (xs.map toString)
def dumpTop (path : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError "unexpected long survivor"
| n+1, c => do
  let k := shape c.front
  IO.println s!"S {hexKey [c.depth,c.even,c.oddCost,k.i,k.j,k.u,k.v]}"
  let opts := options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let r := raw (two z.1 z.2)
    sz := r.length :: sz
    match Bulk.guardedClose r with
    | none => pure ()
    | some m =>
      dumpTop (path ++ [i]) n (topQuery.advance c z m)
  IO.println s!"T {hexKey path};{hexKey sz.reverse}"

def main : IO Unit := dumpTop [0] 9 start
