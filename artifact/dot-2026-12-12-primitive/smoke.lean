import FreshCompact

/-! Execution-only regression examples, not imported by the proofs.
The record-phase rotation by three of the certified word starts 100001. -/
namespace LangtonsAnt.DiagonalStrip.Fresh

private def exampleBits (n : Nat) := prefixBits n (fun i => certifiedColor (3+i))

#guard (exampleBits 104).take 6 == front
#guard accept 10 (exampleBits 104)
#guard quickMatch (exampleBits 104)
#guard !accept 9 (exampleBits 104)
#guard !accept 10 (exampleBits 208)
#guard !quickMatch (exampleBits 208)
#guard !accept 10 front

end LangtonsAnt.DiagonalStrip.Fresh
