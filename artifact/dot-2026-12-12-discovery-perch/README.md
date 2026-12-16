# Endpoint trimming, zero opening loss, and a second tight seed

Import `SnowPerch`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Perch`.

Write V for the number of different sites queried in [0,N),
W for the initially white ones and R=N−V. For any board:

    (max(0,2|2W−V|−7R))² ≤ 16V+96.                    (first_colors)

This removes the earlier additive six, including at N=0,1.
If B is any upper bound for V−W, then

    11V ≤ 27(B+R)+61.                                  (active)

These results are symbolic. No new search is used.

## Pruning to a physical interval

If the first site is queried again, advance the actual state
by one step and shorten the interval. The queried set stays
the same. Only one initial site is flipped, so W changes by
at most one in either direction. Thus |2W−V| changes by at
most two; after doubling, removing one repeat gains at least
three units. If the last site is a duplicate, omit the last
query; both counts are unchanged. The empty and singleton
intervals are already pinned (`short`).

Iterating gives an actual subinterval [k,k+m) with both
endpoints unique, the same V, and a difference in W at most
k. This is `core`; it costs at most one mark for each query
removed on the **left**, none on the right. The pinned form
of the 7/9 bound then gives `retained` and `first_colors`.

For the linear inequality, a pinned interval with one repeat
is impossible. At its first knot, unequal outgoing directions
with opposite bits would force the knot to start at zero.
Equal directions force a second repeat at the successor.
With only two repeats the retained path is simple, at least
three queries shorter, with zero seam adjustment. The fixed
compass pivot 2 gives 8V≤18B+136. With three repeats round
the seven-halves charge down to ten; four or more need no
such rounding. Use the earlier simple-path result at R=0 and
restore the dropped queries, since B+R pays all lost marks.

## A sharp time threshold for the twelve-mark formula

For natural p,q,a put u=max(q−p,0). If

    27u ≤ 11a,      2a ≤ 5u,      a ≤ p,

then qV≤pN+aB+C is universal on finite boards with initial
support size B **iff** C≥max(0,35u−12a) (`optimal`).
When q>p and 27u≤11a, the remaining conditions 2a≤5u and
a≤p are also **necessary** for this particular intercept
(`scope`); we make no claim of necessity for the assumed
lower bound on a.

For strict ink bounds, the complete list of counts attaining
equality at the least intercept (`tight_iff`) is:

* (B,N,V)=(12,35,35), from the established Palm experiment;
* also (11,36,35) when p=a.

To see the second experiment, remove the mark at (0,−1),
start there facing west, and take one white step. This
restores exactly the entire Palm state. Palm's query at time
3 visits that site. Hence the queried sets agree, not only
their cardinalities (`restores`, `encounter`, `seen`).
No uniqueness of the underlying initial states is asserted.

Run `bash check.sh` for strict replay and axiom comparison.
