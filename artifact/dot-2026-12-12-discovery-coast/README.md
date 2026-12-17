# Restricted affine prices for the repeat-budget horizon

Import `SnowLadderPrice`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price`.
Take natural q,a,p. For every B and **0 ≤ R ≤ 2B**, let H(B,R)
be the greatest N attainable with at most R repeats on [0,N)
by a finite starting seed with exactly B distinct marked sites.

`criterion` proves that a natural C exists such that

    q·H(B,R) ≤ aB + pR + C

for all those B,R **if and only if**

* q=0, or
* 2q<a, and either 8q<a+2p or (8q=a+2p and 4p≤11q).

There is no other coefficient restriction. `sufficient` gives
the single choice C=225q²+50q for every admissible triple.
This C depends on q only, not on a,p,B,R or the chosen seed.

On the boundary 8q=a+2p, 2q≤p and 4p≤11q, `sharp` gives
the **exact** criterion for the proposed C: 3q+p≤C.
The lower bound comes from B=1, R=1, H=11. On the upper
side W=2B−R=0 requires separate integer rounding; for W≥1
the slope comparison grants exactly the missing discount.

Necessity uses three independent families: unbroken spirals at
R=0, the near-rail endpoint R=2B, and attainable elbow counts
with W=4k+1. In the strict interior, a full unit of coefficient
margin at both endpoints absorbs the square-root error.

No assertion is made for budgets R>2B. Run `bash check.sh`
for a strict replay and axiom audit.
