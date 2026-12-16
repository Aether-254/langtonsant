# Complete white-discovery intercept diagram

Import `SnowDiagram`, namespace `LangtonsAnt.Oblique.Clock.Snow.Floe`.
Let W(n) count the distinct initially white sites queried in
the half-open time interval [0,n). For natural p,q,C, the
inequality q W(n) ≤ p n + C holds on every initial board for
all n **if and only if**

    5q ≤ 8p    and    C ≥ max(0, 4q−4p, 7q−8p, 9q−11p).

`all_iff` proves the statement on unrestricted boards;
`finite_iff` gives exactly the same criterion when testing
only finite lists of initial marks.

The slope obstruction comes from the earlier train family.
The three nonzero intercept candidates correspond respectively
to a blank start at n=4, a blank start at n=8, and the one-mark
notch at n=11. For sufficiency, integrality and 8W≤5n+17 give
3W≤2n+5 and 4W≤3n+4, using W≤n and a separate n=5 return
argument. Nonnegative combinations of neighboring bounds cover
all remaining slopes.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
