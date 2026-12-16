# A 35-query discovery witness with exactly 12 initial marks

Import `SnowPalm`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Helix`.

`palm` specifies twelve black coordinates and starts at the origin
heading north. `palm_checked` verifies that the initial list has
no duplicates, its length is 12, and all 35 sites queried at times
[0,35) are distinct. This is a direct Lean kernel calculation on
one finite board, not an exhaustive search. `palm_queries` gives
the pointwise first-visit property and the exact white count 23;
it does not include the head at time 35.

Consequences:

* `palm_full` attains the ceiling z(12)=35.
* `through_thirteen` supplies the full all-fresh vertex at every
  B ≤ 13. Together with `diagonal` this gives V=n iff n≤z(B)
  as an existence test with a fixed exact initial count.
* `price_thirteen` gives the same least universal additive price as
  SnowHelixPrice for every B ≤ 13 and q>0, p/q ≥ 3/5.

Run `bash check.sh` for the manifest, strict Lean replay and axiom audit.
