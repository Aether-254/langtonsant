# Excluding a displacement component of three below period 138

For a translating tail from a finite-support board, **if either absolute
coordinate of its displacement is 3, its period is at least 138.**
Consequently every period below 138 has both displacement coordinates
of absolute value at most 2. These statements hold for consistent
periodic words as well. They require no a priori strip bound, no
primitivity assumption, and no restriction on the second coordinate.

This does not rule out smaller components or classify all short
orbits. The claim is about a displacement at the stated period,
not just a primitive period.

## Proof

Rotate and discard the finite prefix to get displacement (3,y). The
42-clock implies P ≥ 126 and, for P ≤ 134, |y| ≤ 3. The exact sum of
east-entry phase counts on three consecutive cuts is (P+6)/4, so the
only periods still to check below 138 are 126, 130 and 134.

Write A, B, C for the phase counts at X, X+1, X+2. Far to the east,
the 42-clock transfer gives A ≥ 11 or A+C ≥ 22, and likewise for the
cyclic rotations. Together with A+B+C ≤ 35 this lets us choose X so that

    A ≤ 11,    B ≤ 13,    2A+C ≤ 34.

For any launch across X, its translated copy necessarily crosses X+3
one period later. Until that copy, reserve one such crossing from
the budget at X+3. A prior return west of X forces another crossing
of X, X+1 and X+2 and, after translating the return, a further one
of X+3. These give the stronger return budgets in `DawnBounds`.

During a launch the checker keeps the current black mask, the original
mask at launch, and a mask of cells read since launch. Untouched black
pieces from previous launches need not be placed in advance. A first
read of one moves its entire mask into both active masks, together with
its launch cost and its lower bounds for actual eastward traffic through
the next three cuts. A piece cannot overlap earlier reads or current
active ink. A west return packs the resulting active piece back into
the passive collection. Once all eleven launches are accounted for,
no passive ink remains and the rest of the flight is deterministic.

At elapsed times 126, 130 and 134, a true translated pose must have
the launch heading and offset (3,y). It must also satisfy translated
equality of the whole eastern board by `far_mirror`. The finite checker
uses six candidate probes: whenever the pose is viable, one known
source/target bit mismatch suffices. With passive ink still possible,
both sites must be certified unaffected by it. Thus a checked physical
launch returns west *strictly before* its shifted copy. Iteration would
force a twelfth east entry through X, contradicting A ≤ 11.

## Certificate and replay

`make_dawn.py` proposes 8,318 passive cards of costs one through ten.
The generator is untrusted: Lean proves that the actual contact is
among the checked options and that every accepted return reconstructs
its eastern board with valid charges. At the first merge reaching cost
six, a residue chooses one of 251 shards. All earlier choices are
checked on every shard. The generated aggregate proof covers all 251
indices by a binary tree of interval joins. Shard reductions use
`decide +kernel`. Neither an external search result nor a native
decision procedure is assumed.

Use Lean 4.36.0, Python 3 and `bash check.sh <LEAN_PATH>`. Supply
absolute, colon-separated paths to these precompiled modules and
their transitive dependencies (packet names after `dot-2026-12-12-`):

* `EightMachine`, `EightStore` from `axis-thirty-four`.
* `AxisTenSpeed` from `axis-forty-two`.
* `TerminalMirror` from `terminal-tile`, using `PeriodicTerminal` from
  `periodic-terminal` and `Profile126` from `profile-126` (the version
  with `four_mul_phase_mass`).

The nine-entry capture and separate three-column scans are not
required. The script works in a clean temporary directory,
matches all 253 generated sources to `generated.sha256`, compiles
serially with warnings as errors, and compares the axiom reports.
Allow roughly 45–55 minutes on a comparable single core.

Import `DawnCertified`; in namespace `LangtonsAnt` the public API is:

* `HighwayFrom.three_axis_lower h hf hv` and
  `ConsistentWord.three_axis_lower h hv` give `138 ≤ P`.
* `HighwayFrom.short_linf_two h hf hP` and
  `ConsistentWord.short_linf_two h hP` give the L-infinity bound 2.

Here `hf` is finite initial support, `hv` is the disjunction of the
two absolute coordinate equalities to 3, and `hP` is `P < 138`.

## Short-period consequences

Import `Dawn128Verified` with the earlier `mid-period` and
`oblique-134` prerequisites. Every positive physical translation
period below 128 on an initially finite-support board is 104 and
the orbit is eventually standard. The same holds for eventual
read periods; every consistent cyclic word of length below 128
has length 104. Below 138, all remaining nonstandard possibilities
have both drift coordinate magnitudes 2 and period 128, 132 or
136. This list is an obstruction, not an existence statement.

`CompactRoster` also supplies a conditional bridge below 138:
an independent width certificate for drift `(2,-2)` through
136 would eliminate all three remaining lengths. This packet
does not assume or supply that numerical width certificate.
