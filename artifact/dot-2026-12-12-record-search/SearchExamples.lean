import SearchCorrect

/-! Small kernel regressions. They test the search implementation,
not the full cutoff or a best-known lower bound on periods. -/
namespace LangtonsAnt.DiagonalStrip.Fresh.Search

def openTrace (W : Nat) (a : Node) : List Bool → Bool
  | [] => canClose a
  | x::xs => possible W a (xs.length+1) &&
    ((known a.pos a.seen).getD x == x) && openTrace W (advance a x) xs

def recordPhase (n : Nat) : Bool :=
  let b := prefixBits 104 (fun i => certifiedColor (n+i))
  b.take 6 == front && openTrace 10 start (b.drop 6)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem standard_record_phase : recordPhase 21 = true := by decide +kernel

theorem bounded_regression : bounded 10 24 = none := by decide +kernel

-- Execution-only coverage of both viable record rotations and a longer
-- cutoff. These tests are not used by the preceding proofs.
#guard (List.range 104).filter recordPhase == [21,31]
#guard (bounded 10 40).isNone

#print axioms standard_record_phase
#print axioms bounded_regression
end LangtonsAnt.DiagonalStrip.Fresh.Search
