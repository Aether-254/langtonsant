# A stricter ceiling for discoveries on a fixed finite board

Import `SnowGate`, namespace `LangtonsAnt.Oblique.Clock.Snow.Late`.
Let V(n) be the number of distinct sites read strictly before n.
Then, for every finite-support state, there exists a time M such
that for **every** T≥M and n≥0,

    5 (V(T+n) − V(T)) ≤ 3n + 14.

No translation assumption and no effective M are needed. For a
translating trajectory with finite support the discovery increment
δ of `FreshVolume` therefore satisfies 5δ ≤ 3P. Neither assertion
claims that the ceiling can be attained.

## Why the cutoff matters

A first visit to one of the initially black sites can happen
arbitrarily late, but there are only finitely many. For a black
read at any other time, the geometric argument needs an earlier
visit at **positive** time. The first return to the initial head
is a separate possible exception. The proof handles both cases,
whether or not a positive return exists (`head`, `cutoff`).

After these exceptions a new site must be white. Moreover the
pattern F,L,F,F,F is impossible, with F a first query and L a
black query. In this pattern, the first and last sites would be
the two opposite neighbors of the black site along its incoming
axis. An earlier positive-time visit already used at least one of
these neighbors (`blocked`).

## Finite certificate

The 162 states combine a read suffix, a four-event marker and a
nonnegative credit. The kernel verifies nine loop-return cues
and checks the transition inequality for every permitted event.
The initial credit is at most 14. No heuristic used to find the
table is trusted.

Run `bash check.sh` for manifest verification, a clean Lean
4.36.0 replay and the axiom audit.
