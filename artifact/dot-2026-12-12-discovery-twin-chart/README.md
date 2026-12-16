# Fixed discovery prices through 11 marks, and at 13 and 15

Import `SnowTwinChart`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Helix`.
The hypothesis `Settled B` means 0 ≤ B ≤ 11 or B=13 or B=15.
It is a scope for these results, not an exclusion at 12 or 14.

Use duplicate-free finite boards with exactly B black sites initially.
Write V for the distinct sites queried in [0,n). Put z=4 for B=0,
otherwise z=floor((5B+10)/2).

* `all_fresh`: V=n is realizable precisely when n ≤ z.
* `price`: for q>0, p/q ≥ 3/5 the least natural C for which
  qV ≤ pn + C on **all** such prefixes is `cost B p q` from
  SnowHelixPrice. This is the maximum of zero and qV−pn at
  the all-fresh point, the late rail point, and (for B>0) the
  earliest maximizing 7/11 point. See the discovery-helix README.
* `steep` identifies the unique pair (z,z) strictly between the
  upper breakpoint and 1, for positive B in scope. That breakpoint
  is 3/4 for odd B ≤ 11, otherwise 2/3.
* At 3/4 for odd B ≤ 11, `odd_face` gives exactly two maximizing
  pairs. At the 2/3 breakpoint for the remaining positive B ≤ 15,
  `broad_face` gives the arithmetic list **conditional on each
  pair's realization**, not existence at every intermediate point.
* `unit` gives all ties at slope 1. At slopes >1, `beyond`
  gives only (0,0) without a restriction on B.

The new full vertices are proved by the two-arm construction at
(B,n) = (8,25), (10,30), (11,32), (13,37), (15,42). Only the
integer hypotheses of the symbolic construction are evaluated.
No trajectory scan is needed.

Run `bash check.sh` for the source manifest, strict Lean replay
and axiom audit.
