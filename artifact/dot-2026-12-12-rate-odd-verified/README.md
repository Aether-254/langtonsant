# No spacing-23 train; positive untagged record periods are at least 25

Import `OddVerified`, namespace `LangtonsAnt.FinitePassage.Span`.
Assume only that the specified initial rectangle encloses all initial
ink. A mark is a departure whose arrival expands the historical
enclosure. It is not an arbitrary first visit or read.

* `SignalCycle.minimum25` applies to **any** positive eventually
  periodic shift of the record bit. It is not an assertion that 25
  occurs or that this signal period is a physical period.
* `no_23_train` forbids 53 marks at offsets 0,23,…,1196 with no
  intervening marks, starting at any tick. No width premise.
  `no_23_window` forbids equality for 1219 consecutive departures
  with **any phase** of a train of spacing 23.
* For n consecutive departures let E be the Hamming distance to a
  train marked at (p+i) mod 23 = 0, with arbitrary start and p.
  `distance_23` gives floor(n/161) ≤ E+8. If both historical spans
  at the start are already at least 23, `distance_23_broad` drops
  the 8. Each exact 161-tick panel contains seven marks, growing
  both spans by at least three. Hence it consumes at least one unit
  of the initial width deficit rounded up in units of three.

The only new numerical proof is `Pulse.Odd.checked23`. It discharges
the six lag roots in `OddTwentyThree`: 1,3,5,7,9,11. Each traversal
runs for at most 115 departures from a white-corner arrival with an
unconstrained northwest background. The untrusted generator supplies
only the split points and branch references; every link is checked
by `OddLink` and every leaf by Lean kernel reduction.

Run `./check.sh --sources` for generation and hash comparison only.
For full strict Lean 4.36.0 replay, pass an absolute search path with
`OddLink`, `OddTwentyThree` and their imports, without generated
odd-height modules. The proof is compiled serially in a fresh
directory and the terminal axiom reports compared.
