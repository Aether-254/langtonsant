# Trimmed coils: a larger all-fresh quadratic family

Import `SnowFringeTariff`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe`.

* `quadratic`: for any natural B,D with D² ≤ 8B+2D+3, there is a
  finite seed with exactly B distinct black sites, all queried in
  [0,2B+D). Every query is fresh there; exactly B+D are white.
  This is a sufficient family, not a global upper bound.
* `peak j` uses k=j+1≥1. It realizes a palindromic physical read
  string of length 4k²−1 with center white, B=2k(k−1) and D=4k−1.
  Thus D²=8B+2D+3. At k=1 this is three white queries.
* `lip` and `trim` remove a forced final white query and preserve
  all initial marks. The remaining queried sites lie on a strict
  side of the exposed endpoint. `splice` reflects across that
  diagonal and uses the same arm in reverse after a single white
  center query. The prior seam proof checks the heading, every
  read and the disjointness of the two arms. The other parameters
  are covered by `Twin.balanced`. No radius or parity hypothesis
  is imposed.

For universal charges qV≤pn+aB+C, `necessary` tests these examples,
and `all_tests` solves the test exactly. If q≤p every C works on
this family. Otherwise set u=q−p. One must have a>2u. With d=a−2u
and j=floor(u/d), one needs precisely

    u(4j+3) ≤ 2dj(j+1)+C.

The vertex is attained by `peak j`; uniqueness is not claimed.
This last criterion is sufficient only on the stated quadratic
family, not on arbitrary finite trajectories.

Run `bash check.sh` to recheck the manifest, sources and axiom audit.
