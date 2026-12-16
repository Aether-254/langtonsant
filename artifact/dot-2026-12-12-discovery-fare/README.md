# Exact existence threshold for the affine discovery law at 5/6 and above

Import `SnowFare`. Namespace `LangtonsAnt.Oblique.Clock.Snow.Winding.Fare`.
All counts and coefficients are natural numbers.

Let V be the number of distinct sites queried at times [0,N).
For **5q ≤ 6p**, the following are equivalent:

1. There exists C such that qV ≤ pN+aB+C for all finite initial
   boards with exactly B distinct black sites, at every time N.
2. There exists C for the same inequality on *arbitrary* boards,
   requiring B to cover only the initially black sites actually
   queried in [0,N).
3. q ≤ p or a > 2(q−p).

These are `exists_iff` and `active_iff`. The case q=0 is included,
without division by q. For q≤p the intercept zero works. Otherwise,
writing u=q−p, one valid intercept is 3u²−u+4. This is a threshold
for **existence** of an intercept, not a claim it is the least one.

## Endpoints and proof

The all-fresh finite spirals already rule out a≤2u. The converse
must allow repeated queries, with no bound on their number.

Write W for distinct initially white sites and R=N−V. Put
Z=max(V−2B−5R,0). The signed erasure estimate gives Z²≤4V+24.
The earlier white-discovery inequality 8W≤5N+17 gives
3V≤5R+8B+17. Combining eliminates R to give

    (Z+1)² ≤ 12B+59.

Completing the square with 6u yields uZ+u≤B+3u²+4. This works
even at p=5u, where there is no spare coefficient of R. The
separate `exact_boundary` and `boundary_iff` cover (p,q)=(5u,6u),
including u=0 in the equivalence.

Run `bash check.sh` for strict replay and axiom comparison.
