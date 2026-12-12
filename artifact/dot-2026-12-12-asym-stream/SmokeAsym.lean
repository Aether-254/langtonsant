import AsymStream

open LangtonsAnt
open LangtonsAnt.Twelve.Energy.Certified

def main : IO Unit := do
  let s : FiniteState := ⟨[],(0,0),.north⟩
  let a := AsymStream.seek s 15000
  let b := WideWindow.Online.Hashed.seek s 13 6 17 15000
  IO.println s!"first asymmetric witness: {a}"
  IO.println s!"first symmetric witness at span 13 advance 17: {b}"
  if a != some 12232 || b != some 12544 then
    throw (IO.userError "unexpected first witness times")
