# Optimal support of the two-arm discovery family

Import `SnowTwinTariff`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff`.

`Test p q a C` checks qV ≤ pn + aB + C only on

    n = V = 2B+D,   D² ≤ 8B + 2D,   B,D natural.

Each point in this family has a physical finite-board witness by
`Twin.realized`, including D=0. This is not a characterization of
all possible trajectories, nor even all self-avoiding trajectories.

## Single inequality

`all_tests` says that the entire family passes if and only if either
q ≤ p, or, writing u=q−p>0, the following conditions hold:

    a > 2u,
    d = a−2u,  k = floor(2u/d),
    4u(k+1) ≤ d·k(k+1) + 2C.

For a price on arbitrary finite boards this is a necessary test
(`needed`), not a sufficient one.

## Exact list of family peaks

At x=2u>0 and d>0 the score, doubled, is xD−2dB. Put
k=floor(x/d) and T(k)=k(k+1)/2. By `all_peaks` the complete
list of maximizing (B,D) for this family is:

* (T(k),2k+2);
* when x=dk, also (T(k−1),2k);
* when x=dk and k is even, also (k²/2,2k+1).

The first point works also at k=0, with (B,D)=(0,2).
The condition x=dk cannot then hold. The upper comparison uses
the one-arm tangent bound with r=D−1, B′=2B. The D=0 case is
handled separately in the comparison. T(k) is integral; an odd
k prevents the extra midpoint because B′=k² would be odd.
The roster proof permits any positive integer x, not just even x.

Run `bash check.sh` for the source manifest, strict Lean replay
and axiom audit.
