# At most half new sites on long late windows

Import `SnowBreakerHalf` for the main theorem, or
`SnowBreakerSharp` for the uniform offset and highway corollary.
Namespace `LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker`.

Write G(T,n) for the number of sites in [T,T+n) queried
for the first time in the entire run. On **each fixed finite
initial board**, there is M such that for every T ≥ M and
every n,

    2 G(T,n) ≤ n + 4.                         (eventual)

The local version `half` works on any board for T ≥ 3 with
`Shoal.Clean s T`: from T onward every first visit reads
white and every other query has an earlier positive-time visit.
This excludes the first return to the initial head, regardless
of color. No assumption that such a return ever occurs.

## Why one bit suffices

A fresh run consists of at most three first visits F, and
when it ends at least two old queries O follow. After FFFOO
carry a one-unit debt. An intervening FFOO carries the same
debt. If another fresh pair starts immediately, the two O
read black by `twin_turns` (using the entry color, the
previous positive-time visit and whiteness). The next
triple while charged must be followed by **four** old
queries (`load`, `Loaded.pairs`). Thus a charged triple
repays the debt. A single FOO or one O can also pay it.

`chunk` proves these transitions. Every complete block
satisfies 2G + incoming ≤ n + outgoing. A truncated block
has at most three discoveries and incoming at most one.
`budget` covers every end time, including a sequence of
pairs without any later triple.

## Scope

`sharp`: 4 is the least offset at this slope **uniformly**
over the finite clean windows above, even with an arbitrarily
large prescribed lower bound on T. The witness is G(T,8)=6
on even lines of varying length. This does not assert optimality
of the slope or of the eventual offset for any one seed.

`translating`: a finite-support translating orbit of positive
period P has steady discovery gain at most floor(P/2). The
starting index T+PK uses the explicit base and gate hypotheses
of `Survey.temporal_blocks`.

Run `bash check.sh` for strict replay and axiom audit.
