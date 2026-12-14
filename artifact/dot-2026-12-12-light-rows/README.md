# Thirteen visits per three interior odd rows

Import `LightCertified`, namespace `LangtonsAnt.OddTransit.Light`.
No period cap or strip hypothesis is assumed.

## Bounds

* `period_width h hz` works for every consistent word of zero layer
  drift. If W = max(x+y) − min(x+y), then **13W ≤ 3P + 10**.
* The same theorem retains the stronger rounded bound
  **P ≥ 4W + 2q + 2((k−q) mod 2)**, where k is either absolute drift
  component and q = floor(max(W−6, 0)/6). In Lean this is `price k W`.
* `physical_width hf h hx he` yields the same inequalities on the
  exact attained transverse span of a finite-support diagonal tail,
  for either orientation and any initial heading. `difference`
  bounds the difference of any two transverse positions in that tail.

These statements constrain translating tails. They do not assert
that every initial board has one, or that equality is attained.

## Local obstruction

For the following local statements the word points southeast.
An interior odd row is *thin* if visited exactly four times in the
period. Its phases are one black transit in each direction and their
two distinct white predecessors in stable rank.

* `thin_pair`: if two consecutive odd rows are thin, no white phase
  in either row can depart toward their intervening even row.
* `thirteen`: three consecutive interior odd rows cannot all be thin.
  The middle row has a white phase; it must depart in one of the
  two directions, contradicting one of the adjacent-pair tests.

Pay for the two end pairs of rows by `WallPrice`. Among the remaining
odd rows take disjoint triples at thirteen visits each and any
leftover rows at four visits each. This gives q extra visits in the
half-period. Round by the odd checkerboard congruence in `OddLedger`.

## Why the local reduction is finite

Label the lower upward and downward transits U and C, the upper upward
and downward transits V and D. Name the white predecessors of U,C,D,V
respectively a,b,c,d. The two-step matching through the intervening
even row has just two incoming endpoints U,D and two outgoing endpoints
V,C. Every other live node is both an input and an output. Cut the
physical phase order at U. Each matched edge increases the cyclic
time. Until V every phase lies below the upper row or enters it from
below, so V precedes D. Consequently the live arcs form two paths,
U to V and D to C, whose interior nodes are a subpermutation of a,b,c,d.

For each ordered selection of one to four of these labels, split it
between the two paths. This gives 260 nonempty split traces. The
checker computes relative horizontal offsets and two-step times along
each path. At equal lane residue, the score k·i − P·x is strictly
increasing in stable rank. A predecessor comparison has same-lane
coordinates and positive score difference. A single comparison, or a
sum of two, can cancel the unknown path starts. In that case a lane
difference of one is impossible, and score can increase only by elapsed
time or westward motion. Check those necessary conditions for the
white predecessor labels and for each black read on the intervening
row. If the entire intervening row is white it cannot have a repeated
lane; three consecutive crossing edges would force such a repeat.

`LightGraph` defines the scan and proves its coverage. `LightChecked`
closes it by Lean kernel reduction. `LightFlow` and `LightOrder` prove
the two-path decomposition; `LightRows`, `LightMeter`, `LightPotential`
and `LightBridge` transfer the physical word to the necessary tests.
`LightWidth` does the counting and handles the opposite drift sign
by realization and physical alignment at the same period.

## Verification

From the repository root use `bash path/to/check.sh .`, or pass
`--direct` with the imports already visible. The script verifies
SHA-256 digests, strictly rebuilds ten modules, and audits all public
theorem axioms. The 260-trace calculation needs no generated data,
external solver, or native decision procedure.

