# Finite odd trains force their own future

Run `bash check.sh "$LEAN_PATH"` under Lean 4.36.0 with **CornerCone**
(from the symbolic corner packet), **RecordPersist** (from the global record
packet), and their transitive imports on the search path. The script rebuilds
these eight modules in a temporary directory and compares their strict axiom
logs. No numerical corner tables, computed examples, or conjectural results
are imported.

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip`. A view contains
the actual initial state and four fixed bounds enclosing its initial ink.
A mark at time t records that the move from time t to t+1 enlarges the
historical bounding rectangle. A train starts with a mark at time t and has
exactly one mark every q ticks thereafter. Gaps control all intervening
unmarked ticks, not just the marked times.

For any m > 0 set

* q = 2m + 1,
* C = floor((m+1)/2) · 2^(m(m+1)/2),
* S = 2q + 2C + 2,
* H = 2q + 4C + 2.

The results concern **the very same observed orbit**, not existence of
another initial board:

* `translated`: S full exact gaps force a true translating regime. There
  are nonnegative j and positive k with k ≤ C and j+2k < S such that
  `HighwayFrom s (t+q*j+1) (q*(2*k)) w`, with |w.x| = |w.y| = k. This
  establishes a physical period, not necessarily a primitive one.
* `perpetual`: H exact gaps iff the given departure signal at offset i
  is marked exactly when i mod q = 0 for every i ≥ 0. The last inspected
  departure is t+qH, **inclusive**: H+1 marks in qH+1 ticks.
* `certificate`: combines both conclusions under the H-gap premise.
  There is no largeness assumption on the starting rectangle.

Why a collision suffices: at most 2q initial gaps make both widths large.
A rotation and at most one discarded gap put the marks on the east and
south sides alternately. At eastern arrivals, the incoming lag is in
1…m with parity fixed by m. The fresh column and everything farther east
are white. Everything strictly south of the current corner is white too:
the next southern arrival certifies it and the current interval cannot
touch it. The only unknown cells relevant to the forward half-plane have
relative coordinates u ≥ 1, v ≥ 0, u+v ≤ m. Their triangular word and
the parity-compressed lag give at most C keys. A repeat among C+1 eastern
arrivals uses equally oriented starts at an **even** gap distance. The
intermediate query bound and full half-plane restart yield an ordinary
`HighwayCertificate` after rotation. This propagates the shifted guard
through every copy, even for unqueried exterior cells.

The extra 2C gaps cover one saturated record block after the first
translating period. Every required mark then persists to later copies;
an extra mark would persist too and exceed the exact eventual per-period
count. This rules out extra marks even before the eventual counting
threshold. The initial finite gaps supply the prefix before saturation.

These are sufficient finite horizons, not optimality claims. They neither
assert that such a train occurs nor identify every translating orbit as
standard.
