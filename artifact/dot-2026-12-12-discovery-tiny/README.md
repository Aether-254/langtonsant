# Exact discovery prices for zero, one or two marks

Import `SnowTinySplice`. Statements are in
`LangtonsAnt.Oblique.Clock.Snow.Tiny`.

Fix a duplicate-free finite initial board of exactly B black sites.
In [0,n), let V be the number of different sites queried. Optimize
qV − pn over **all** such initial states and n, where q > 0.

| B | (t,m) | z | breakpoint |
|---|---|---:|---:|
| 0 | (8,7) | 4 | 3/4 |
| 1 | (11,10) | 7 | 3/4 |
| 2 | (19,16) | 10 | 2/3 |

For **p/q ≥ 3/5** the optimal value is

    max(0, qm − pt, qz − pz).

`cost_iff` gives the exact constant criterion; the natural
subtractions in `cost` truncate at zero.

## Exhaustive maximizing pairs

For **p/q > 3/5**, `above` is a full iff, including attainability.
Write r for the breakpoint in the table.

* Below r: just (t,m).
* At r: (t,m) and (z,z), plus **(13,12)** if B=2.
* Between r and 1: just (z,z).
* At 1: all (n,n) with 0 ≤ n ≤ z.
* Above 1: just (0,0).

At the separate endpoint 3/5, `three_five` gives equality for a
*realizable* pair exactly when n=t+5j and V=m+3j for some j ≥ 0.
This last formula does not state that every j is realizable.

## Why the two-mark middle pair matters

At slope 2/3 with two marks, the previous inequalities and
integrality leave exactly four candidates: (19,16), (16,14),
(13,12), (10,10). The board with marks at (0,1) and (1,1),
starting at the origin facing north, realizes (13,12).
The arithmetically possible **(16,14) is excluded**.

Indeed the first four turns must be right; query 4 is already
a revisit. Two more consecutive revisits cannot fit. A suffix
LRRR would force exactly such a pair when both queries are in
the observed interval. Combining this with the credit on the
L row leaves just three possible words of length eleven. The
formal proof checks positions along these three specified paths.
The ink budget forces the next two turns to be right, after which
all three cases have consecutive returns. No trajectory search
or new suffix table is used.

`joint` proves the exact realizability statement for the breakpoints.
`two_marks` is the concrete three-pair corollary.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and comparison with the recorded axiom reports.
