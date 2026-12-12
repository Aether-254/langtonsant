import FreshCount

open LangtonsAnt
open LangtonsAnt.FreshPieces.Seven.Rendezvous.Online

def demo : FiniteState :=
  ⟨[(-3,0),(-1,3),(-2,-1),(-2,4),(-3,1),(-1,-1),(-1,2)],(-1,2),.south⟩

def main : IO Unit := do
  let j := seek demo .north 809
  IO.println s!"first sparse east-cut witness through time 809: {j}"
  if j != some 809 then throw (IO.userError "unexpected sparse-cut result")
