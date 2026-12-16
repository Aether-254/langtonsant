# Repeated sites, opposite departures, and the 4/5 boundary

Import `SnowFourFifths`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Quarter`.

For an arbitrary board and the queries at times [0,N), write
V for the number of different sites, W for initially white
sites among those V, and R=N−V. Then

    max(0, |2W−V|−4R−2)² ≤ 4V+24.                     (first_colors)

If B covers the number V−W of distinct initial marks queried,
then Z=max(0,V−2B−4R−2) satisfies

    7Z²+20Z ≤ 88B+400.                                     (active)

In particular, for natural p,q,a with 4q≤5p, the existence of
an intercept C making qV≤pN+aB+C universal is equivalent to

    q≤p    or    2·max(0,q−p)<a.

This is true both for finite initial supports with B the size
of the entire support (`exists_iff`) and for arbitrary boards
with B any upper bound for active initial marks (`active_iff`).
For p=4u,q=5u this says exactly u=0 or 2u<a (`boundary_iff`).
No extra margin in p is needed for these assertions. If q>p
and the criterion holds, one working C with u=q−p is

    floor((1936u²+352u+2900)/616).

This is not asserted to be least. Necessity uses earlier
all-fresh spirals; no new numerical checks or examples are used.

## Why another repeat is available

At the first repeated site, with queries i<j and the rest of
the path the tail, delete the simple loop [i,j). The retained
departure is the one at j; the sign at the join may change.
Earlier erasure lemmas account for one repeat j, and another
when both outgoing directions coincide and j+1 is queried.

If some later query of the knot has the opposite departure
and opposite color to j, its incoming edge must be the same
as at j. The predecessor site at j−1 is therefore visited in
the tail. The first tail visit to it was a repeat but is fresh
after erasure. The three potential charge sites i, i+1 and j−1
are pairwise distinct (`Knot.separate_sites`); in particular,
no two-step loop is possible. `Knot.pay_prior` proves the extra
unit of *lost repeat count* even when both standard charges
apply. Repeat counts telescope across cuts: no erased repeat
time is counted twice. This does not require a global
distinctness assertion for sites belonging to different cuts.

## Controlling the changed colors

Intermediate paths need not be physical. On any alternating
path, count a defect F only for two consecutive queries in one
site's subsequence that both turn right and have opposite
departures. The first cut cannot introduce a net defect
without spending an extra repeat as above (`Knot.balance`).

Let T count signed turns, right positive; Q count repeats that
turn right; and O be the opening right-turn indicator. The
potential T−3R−3F−2Q−O cannot decrease through a cut except
possibly by one when j is the last query. There the retained
path is already simple (`Path.reduce4`). On a physical orbit
the initial defect count is zero and T+R−2Q=2W−V. Reflection
and the existing simple-arc estimate complete the sign bound.
The energy argument never assumes that intermediate erased
paths obey the color-flip rule.

Run `bash check.sh` for strict replay and axiom comparison.
