import CompassScan
import NonetWitness

open LangtonsAnt.FreshPieces.CutSearch

def main : IO Unit := do
  IO.println s!"any frame nine-entry result: {reprStr (compassSeek 27 9 exampleSeed 1775)}"
