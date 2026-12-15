# Recent cells, long gaps and black cache events

Entry point `import RecentBook`, namespace
`LangtonsAnt.RangePower.Root.TraceBook.Recent`. Use Lean
4.36.0 with compiled `LedgerBook`, `EndGrowth` (from the
EndBook package), the release `BlackCountBound`, and their
dependencies on an absolute colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

All boards are allowed. Start at time T even when T<W.
The W-step history at t is the **real** cache of sites visited
at times [max(0,t−W),t), before querying time t. It is not
cleared when the measured window [T,T+n) starts.

## All-color gaps

F = length of `distant s W T n` counts query times with no
previous visit to that site in the preceding W steps
(`distant_mem`). First visits count; colors do not matter.
Via `demand` this is a no-prefetch plan of capacity W. It follows
that F≥floor(n/(H(W)+1)) for every W (`positive`), with H
the BandEscape horizon. The sharper short-trace lines give,
for instance,

    W=11:   7n ≤ 48F+189
    W=18:    n ≤ 56F+55.

No optimality is claimed for this particular history policy.

## Black misses and evictions

The release counter M=`BlackCountBound.missCount s W T n`
only counts **black** distant queries (`dark`); the preceding
all-color bounds do not apply to it. Let E be the release
`evictionCount`, B₀ and B₁ the black live cache sizes at
T and T+n, and R₀ the number of recent sites at T.

Whenever the actual n queries use at most m≤18 different
sites and n>chart(m,j), both B₀+M and R₀−B₀+F−M exceed j
(`interval` with the checked chart). If W>0, B₁+E also
exceeds j (`endpoint_cost`). Indeed B₀+M covers the initially
black queried sites. The cache balance and the local signed
turn identity imply B₁+E covers at least the terminal black
count on the queried sites. The terminal profile then applies.

In particular for ≥53 queries **on at most 18 sites**, each
of M and E is ≥7−W for positive W. At W=4 each is at least
three. This is a conditional local result, not a general density
bound for black misses.
