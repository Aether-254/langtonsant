# Exact affine obstruction from the extended spiral family

Import `SnowDual`. Statements are in
`LangtonsAnt.Oblique.Clock.Snow.Spiral.Dual`.

Consider a proposed rule qV ≤ pn + aB + C, with natural
coefficients and V the number of distinct queries in [0,n).
`Test` checks it **only** on the family

    B,r ≥ 0,    r² ≤ 4B+1,    n = V = 2B+3+r.

Each such point is realized by an exact B-mark finite board
(`Spiral.exact_marks`). `all_tests` reduces the infinitely many
tests to one condition:

* If q ≤ p they always pass.
* Otherwise let u=q−p. Necessarily a > 2u.
  Put d=a−2u, k=floor(u/d). The necessary and sufficient
  condition **for this family** is

      u(2k+4) ≤ d·k(k+1) + C.

`needed` gives the necessary implication for all initial
finite boards. The converse for all boards does not follow:
this family has no revisits.

## Why these integers appear

For every nonnegative j, the elementary inequality
j r ≤ B + j² follows from r² ≤ 4B+1 and integrality.
Choose either j=k or j=k+1 according to which side of
r=2k+1 is being compared. The two bounds meet at

    B=k(k+1),    r=2k+1.

`maximize` and `peak` prove optimality there; `witness` provides
a physical board. If u/d is a positive integer k the optimizer
is not singled out: the three points with r=2k−1,2k,2k+1 and
B=k(k−1),k²,k(k+1) all tie (`integral`, indexed by k−1).

Run `bash check.sh` for the source manifest, strict Lean replay
and axiom audit.
