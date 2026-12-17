# How the maximum repeat-budget horizon grows

Import `SnowLadder`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder`.
Let H be the greatest N with at most R repeat queries on [0,N)
among finite seeds with exactly B distinct initial marks.
Take **0 ≤ R ≤ 2B** and put

    W = 2B−R,    L = H−2B−3R,
    P = min(floor((W+7)/4), floor(sqrt B)).

`uniform` proves L≥2 and

    P ≤ L+1,             L ≤ 30P+50.

Thus the correction is of order P whenever P grows, without a
fixed density or divisibility hypothesis. In fact `geometry`
and `sources` give the more precise simultaneous estimates

    4L ≤ W+23,          2(L−8)₊² ≤ 1720B+1805,
    12W ≤ 3L²+24L+64,   W+7 ≤ 4L or 8B ≤ 5L²+37.

At the all-fresh end, `leading` retains the exact square-root
coefficient:

    2B+2R+floor(sqrt(8B))−5 ≤ H ≤ 2B+9R+floor(sqrt(8B))+8.

In particular, if B grows and R=o(sqrt B), the leading term in
H−2B is sqrt(8B). No sharp linear coefficient for R is claimed.

The upper estimates use a maximizing seed at H. The lower
estimates instead use the optimum at H+1; it cannot be all
fresh, even for R=0. If that longer horizon exceeds 8B the
near-edge inequality already follows. `exists_bounds` includes
attainment and the endpoint characterization. Different budgets
do not require a common orbit.

Run `bash check.sh` for a strict replay and axiom audit.
