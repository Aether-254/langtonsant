# At most two exceptional blocks, even with unbounded thresholds

Import `NoisyBlocks` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy`). Replay
with `bash check.sh PATH` supplying **CostLedger** and dependencies.

Assume some physical translation of a single trajectory. Then
`two_blocks` supplies one U independent of the observer, start and
block size. For any supplied initial thresholds p, start t ≥ U, and
k disjoint consecutive blocks of n departures, it gives an explicit
duplicate-free list of at most two exceptional block indices. For
each other block its observed bits agree **exactly** with a prefix
of some periodic varying-observer limit word of that trajectory.
Neither n nor U needs to be a multiple of a period. The word can
change between blocks. The same p is used across the k blocks but
may be chosen afresh for each experiment; it need not enclose ink
or obey any bound.

The two lamps record which **absolute departure parities** have had
at least one visible record since U. On the late translating tail,
all head-only baseline records of one parity have the same outward
side. Once a mark of that parity is visible, the observer cannot hide
a later mark on that side. Freezing the lamps at a block boundary
thus reproduces the block if no lamp switches on during it. The
frozen word is itself a periodic limit by the parity projection
criterion. The sum of the lamps' values is nondecreasing and at
most two; this bounds all switch blocks, including endpoints.

A block on the list need not actually disagree with every candidate;
the assertion is an upper bound on exceptions, not a sharpness claim.
