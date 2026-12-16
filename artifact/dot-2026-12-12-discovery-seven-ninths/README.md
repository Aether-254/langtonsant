# First-return liability and the 7/9 boundary

Import `SnowSevenNinths`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Seven`.

On any board let V denote the number of distinct queried sites
at times [0,N), W those initially white, R=N−V, and B any upper
bound for V−W. Then

    (max(0,2|2W−V|−7R−6))² ≤ 16V+96,                  (first_colors)
    11Z²+80Z ≤ 576B+2480,      Z=max(0,2V−4B−7R−6).         (active)

For natural p,q,a with **7q≤9p**, a universal intercept C with

    qV ≤ pN+aB+C

exists exactly when q≤p or 2·max(q−p,0)<a. The criterion
covers both active marks on arbitrary boards (`active_iff`)
and the size of the entire initial support on finite boards
(`exists_iff`). At p=7k,q=9k the test is k=0 or 4k<a.
For q>p, u=q−p and a>2u a sufficient intercept is

    floor((20736u²+7488u+28880)/6336).

We do not claim that this constant or time slope is sharp.

## Sign accounting after erasure

Work on any path that alternates axes and turns according to
its own bits, even if no board realizes them. T is the signed
turn count (right positive), R counts repeat query times,
Q counts positive turns on repeats, F counts consecutive
white-white pairs in each site's visit list with opposite
departures. Let O indicate a white opening bit and I indicate
a black opening bit whose **first return within [0,N)** is
white and departs in the opposite direction. No return means
I=0. O reads the path's bit at time zero even for N=0; its
bounded auxiliary cost is harmless there. H=3O+2I lies in [0,3].

The potential 2T−5R−7F−4Q−H does not decrease under the
first-repeat erasure, except by at most three at a terminal
cut leaving an already simple path. The explicit cases in
`Path.Knot.seam7` include equal departures (with and without
a new defect), opposite departures of either color pair,
and both mixed cases. A new opposing white return after a
black cut forces the already proved loss of a repeat at the
old predecessor. This supplies the extra payment in
`debt_pay`; one does not assume clean colors after any cut.

The auxiliary `Path.Pinned` hypothesis means that the **first
and last queried sites** occur nowhere else in [0,N); the
position at time N is unrestricted. Under this hypothesis
the first knot is interior, both uniqueness conditions survive
the splice, and the opening cost is unchanged. The projected
lemma `Path.Clean.absolute7` therefore allows additive term
zero for pinned inputs instead of six for all inputs. Its
color-alternation assumption is needed only on the original
path. The final physical theorem does not require pinning.

Run `bash check.sh` for strict replay and axiom comparison.
No new enumeration is used.
