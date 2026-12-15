# Six units per seam for diagonal winding at least three

Let P be a consistent cyclic word's period, k its x drift, and W the
span (maximum minus minimum) of x+y. When the y drift equals −k
and |k| ≥ 3,

    6 W + 2 (k mod 2) ≤ P + 8.

At |k| = 3 the two previously checked wall clocks also imply

    6 W + 30 ≤ P.

The second estimate is strongest at large widths. Together with the
older 4 W + 70 ≤ P it implies both 11 W + 76 ≤ 2 P and 17 W + 104 ≤ 3 P.
These are necessary conditions only. No new period or drift is shown
to exist; the six-unit ledger is not asserted at winding two.

## Public entry points

* `LangtonsAnt.OddTransit.Coral.period_width`, `physical_width` and
  `difference` in `CoralCertified`: consistent words and finite-support
  translating tails in all signed diagonal directions. For a physical
  tail W measures the signed transverse coordinate after alignment.
* `Coral.splice`: for k ≥ 3 and a wall crossing tally M, odd cut
  indices 1 ≤ d ≤ n ≤ W, M(d) ≥ a and M(n)+c ≤ P/2 imply
  2(a+c)+6(n−d) ≤ P+8. This does not depend on the wall searches.
* `LangtonsAnt.RankPorts.Vault.coral_width`, `coral_signed`, `coral_physical` and
  `coral_difference` in `CoralCrest`: the stronger three-lane version.
  It uses nine lower cuts at cost 30 and seven upper cuts at cost 36
  together with the period parity.

## Local proof

A low odd row (at most seven visits) has an up and a down transit,
two matched white predecessors, and at most three unmatched whites.
For a face with e unmatched and m matched whites, charge

    min(4, e + (if aligned then 2 else 3−m)).

Its two faces together cost at most the row's visits. On a seam
between two low rows, Ray, Tide, Gulf, Atoll and the alignment
congruence leave three possible deficits. One is the old Atoll floor
case. The four-white case reduces to two explicit ordered diagrams:
one violates a four-step color switch, and the other forces k to
divide 2. The mixed five-white case forces k=3; a dark middle read
needs an earlier white read in its own translating class, but the
only such white candidate is too late. All finite path enumerations
are kernel proofs with no external data or solver assumptions.

A heavy face starts at four and receives an extra unit only when
the row has at least nine visits and the face carries at least five
crossings. Reef and Pelagic force both thresholds whenever a low
neighbor pays only one. Two extra units force at least ten visits
by crossing conservation. This proves that every internal seam earns
six; the exposed walls and the odd-cut splice each lose at most four
units in the half-period ledger.

## Replay

With the dependencies in `check.sh` built and on LEAN_PATH, run
`bash check.sh --direct`. Alternatively, from a checkout containing
those dependencies, run `bash path/to/check.sh .`. The script verifies
source hashes, builds in a temporary directory with warnings as errors,
and checks the axioms of all public theorems.
