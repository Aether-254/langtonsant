import CutSearch
import AxisCaptureSharp

open LangtonsAnt
open LangtonsAnt.FreshPieces

def main : IO Unit := do
  let a := CutSearch.seek 18 8 Seven.Rendezvous.southeast .north 1001
  let b := CutSearch.seek 18 7 Seven.Rendezvous.southeast .north 1001
  IO.println s!"eight-entry result: {a}; seven-entry result: {b}"
  if a != some 1001 || b.isSome then throw (IO.userError "unexpected sparse-cut results")
