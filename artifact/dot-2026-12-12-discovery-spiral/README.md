# A self-avoiding coil with an exact initial ink budget

Import `SnowSpiral`, namespace `LangtonsAnt.Oblique.Clock.Snow.Spiral`.
For each natural k, `family` supplies a duplicate-free finite
initial board with B=k²−k black sites. Every query at a time
in [0,n), n=2k²+2, is a first visit. In particular

    V(n) = 2k²+2,      W(n) = k²+k+2,

where V counts all distinct sites and W those initially white.
Both k=0 and k=1 are included. The boards depend on k. This
does **not** give a single finite initial board that discovers
a new site forever.

## Construction

A trace stores an actual finite initial list. At an unvisited
site one can plant a mark on that initial board without changing
the previous motions. `Trace.push` formalizes this fact. Each
pair moves horizontally and then vertically. In signed diagonal
coordinates (u,v)=±(x+y,x−y), it advances by 2 in one coordinate.

At the start of half-circuit k, place the head at the local
origin. The old footprint satisfies −1≤u<2k, 0<v≤2k, and
v=1 implies u=−1. Thus the next k pairs on the u-side and
then k+1 pairs on the v-side have disjoint half-open footprints
and miss every older point. Reverse both signs at the new
endpoint and the footprint condition is restored. Two additional
white queries finish the construction.

## Consequences for affine prices

If q V(n) ≤ p n + a B + C holds for all finite starts, then
`paid` requires, when p<q,

    6q ≤ 8p+a,    2q < 2p+a,
    q(2k²+2)+ak ≤ p(2k²+2)+ak²+C     for every k.

In particular no constant C makes 3V≤2n+2B+C universal.
The k=3 board also implies that a=6q−8p and C=4q−3p cannot
continue to work above p/q=20/31. This does not assert that
these coefficients suffice at that endpoint.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
