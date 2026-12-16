# The exact time and volume of an interior maximum

Import `SnowCenter`, namespace `LangtonsAnt.Oblique.Clock.Snow.Center`.
Fix an exact finite initial black count B, and let V(n) count
distinct sites queried at times [0,n). Write

    t = 8,      m = 7        if B=0;
    t = 8B+3,   m = 6B+4     if B>0.

For natural p,q with 3q < 5p and 11p < 7q, the maximum of
q V(n)−p n is attained **only** at the pair (n,V(n))=(t,m).
`interior` proves this equivalence on each actual run,
`simultaneous` proves existence exactly for that pair and
`sample` provides a single extremizer for all interior slopes.
The uniqueness is of the pair, not the initial board.

## Endpoint offsets

For a specified finite board and time, the corresponding
necessary and sufficient tests on its **measured** V(n) are

* At 3/5: n=t+5j and V(n)=m+3j for some natural j.
* At 7/11: n+11k=t and V(n)+7k=m for some natural k.

The offset in either equality is the slack
5n+8m−8V(n)−5t of the 5/8 bound. At 7/11 the blank case
forces k=0. For B>0 the necessary restriction 2k<B follows
from V(n)≤n. These statements do not imply that every offset
is realizable. See `SnowRatchet.family` in the separate
turning-rails packet for a proved sufficient range at 7/11.

Run `bash check.sh` for manifest verification, Lean 4.36.0
replay and the axiom audit.
