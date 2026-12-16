# A strict all-fresh bound past 35 queries

Import `SnowClear`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear`.

Suppose all N queries at times [0,N) are distinct and N ≥ 39.
Write W for the number of first visits on white. Then

    5W < 3N + 10.

No finite-support assumption is needed for `strict`.
Equality would require N divisible by 5, so the same strict
inequality holds at 36, 37 and 38 by arithmetic (`above35`).
This cutoff is sharp by the separate 35-query discovery-palm witness.
For a finite starting list of length B, `strict_marks` implies

    2N < 5B + 10.

In particular B=14 rules out V=N=40 (`excludes40`).
`fourteen` is exact: a duplicate-free 14-mark board with V=N
exists if and only if N ≤ 39. Its positive side uses the two-arm
construction with D=11, not an inferred survival of a search.

## Cut and indexing

A hypothetical equality has score 10W+V ≥ 7N+20. The same Glaze
table used at opening credit 23 now starts after exactly four
reads. A black observation in the first three positions would
force strictly lower score. The fourth cannot also be white:
four right turns would force a revisit at t=4. Thus the opening
is RRRL. The next location in canonical coordinates is (0,−2),
heading south, and its four predecessors are the strict history

    [(0,−1), (1,−1), (1,0), (0,0)].

At that cut row 7 has credit 14. Every future edge through N must
be tight: otherwise the checked remaining upper bound would be
too low. Return cues and previously visited sites are impossible
on an all-fresh prefix. The single fixed `reject` leaf therefore
has zero allowed revisits, and 35 queries **after** the four
opening observations, i.e. at t=4,…,38. It proves rejection
at horizon 39 and all larger horizons. It does not reject the
35-query positive witness in discovery-palm.

Run `bash check.sh` for the manifest, strict kernel replay and
the audit.
