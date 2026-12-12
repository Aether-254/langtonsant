# Clocked port scan through period 124

The export `LangtonsAnt.RankPorts.sight_layerWidth_le_thirteen` in
SightSpan.lean bounds the transverse span by 13 for every consistent
word of period P ≤ 124 and drift (2,−2). No candidate seed or prior
span bound is assumed. This does not assert that every finite-board
orbit eventually translates.

## Consequences and scope

`Period126Verified` combines the checked width bound with the existing
42-clock. Any positive translating period below 126 of a finite-support
orbit is 104 and the orbit is standard. The same applies to eventual
read periods, and a consistent word below 126 must have period 104.
`ShortRoster126` identifies precisely the same 104 distinct cyclic
standard words throughout this enlarged range, with the executable
roster checker agreeing with the general consistency checker.
These results do not require a prior confinement hypothesis on the
finite-support orbit. They do not show that the orbit ever translates.

## Search

Use the proper-prefix retiming from PaddedClock with H = 124, choosing
the unexposed seam on the opposite wall. If the span were ≥ 14, the
first seven cuts from the two ends would be disjoint. Their total cost
is at most P/2 ≤ 62, so either the top costs at most 32 or the bottom
at most 29. The two parity accounts have caps 30 and 32. The true
shortfall is the same in each account, namely 31−P/4.

At the chosen end, shifting by half the drift exchanges the two lanes
and adds H to the time of the new second lane. RankedRelabel proves
equivariance of these clock shifts. Thus the first lane may be chosen
to have weakly fewer visits at the first layer. When querying the cheap
opposite-prefix atlas, the same orientation is retained and its seam is
chosen independently. No such ordering is imposed in the cheap searches.

RankedPeek and RankedReserve charge an extra one- or two-step lookahead
before closure. If a lane with near incidences i,o has q through visits
and p is 0 or 1 according to the layer parity, then

    q ≡ i+o (mod 2),    q ≥ |i−o|,    q ≥ floor((i+o+2p)/3).

The sum of the two far incidences in this lane must be at least q
and at least 4q−2p−i−o. Half the sum over both lanes is a lower bound
on the next crossing count. Either lane's incidences must fit in the
next *pair* of crossing counts. This is used only as a necessary test;
a surviving pair still goes through full matrix closure.

If the two displayed remaining balances total at most 21, test every
possible common shortfall and use the kernel-checked opposite atlas
to rule out impossible remaining shapes. Cheap scans certify that
every relevant such prefix has length at most six. The two deep scans
reject every branch before reaching the thirteenth cut.

## Whole-matrix arithmetic

BulkCore and BulkCorrect pack the entire difference matrix, not just
each row, in radix 2^17. Multiplication by a row/column repunit broadcasts
the pivot column/row; a guard mask implements simultaneous max-plus
relaxation of all entries. For a live model the existing row bounds
preclude inter-row carry or borrow. Every update is proved to agree
with a RankedPacked sweep on a live matrix, so checked survivors preserve
the model. No correctness assumption about a discarded candidate or
machine arithmetic is made.

## Replay

These are additive modules. Existing imports are RankedPacked,
RankedShape, RankedAtlas, RankedPartition and BandBudgets (the latter
supplies the horizon-independent seam and common Padded* definitions).
No previous kernel-search leaf module must be rebuilt for this scan.

Build SightSpan, then run AuditSight.lean for the public axioms. The
`bash check.sh <precompiled-LEAN_PATH>` script replays from isolated
sources; provide the ranked, Period116Bridge Clock42Verified, and ShortRoster dependencies.
To compare the four mechanical conjunction partitions byte for byte
run `python3 regenerate_sight.py` after building RankedSight; add
`--output PATH` to emit a separate copy. The interpreter traversal
of 7,053 prefix states and 10,813 matrix checks only chooses partitions;
the theorem leaves are all proved by `decide +kernel`, and every
partition step has a kernel-checked coverage theorem.
