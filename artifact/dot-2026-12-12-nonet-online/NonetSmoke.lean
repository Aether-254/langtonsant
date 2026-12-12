import NonetOnline
import NonetWitness

open LangtonsAnt LangtonsAnt.FreshPieces.CutSearch

def main : IO Unit := do
  let a := seekNonet exampleSeed .north 1775
  let b := seek 18 8 exampleSeed .north 1775
  IO.println s!"nine-entry result: {a}; eight-entry result: {b}"
  if a != some 1775 || b.isSome then
    throw (IO.userError "unexpected example results")
