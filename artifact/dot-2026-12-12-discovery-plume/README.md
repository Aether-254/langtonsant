# Twelve marks price an interval of affine discovery laws

Import `SnowPlume`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Plume`.

Let V be the number of different sites queried at times [0,N)
on a board with B initial marks. For natural p,q,a,C put
u=max(q−p,0). Suppose

    27u ≤ 11a,     2a ≤ 5u,     65u ≤ p+25a.

Then qV ≤ pN+aB+C holds for every finite initial board and
every N **if and only if**

    C ≥ max(0,35u−12a).                                  (optimal)

In particular this covers all p≥4u and a/u between 27/11
and 5/2 inclusive if u>0. At the lower endpoint it needs
only p≥40u/11, at the upper endpoint only p≥5u/2.
If q≤p the hypotheses force a=0 and C=0 works. No division
by q or u enters the criterion.

The tight experiment for u>0 is the previously verified
`Helix.palm`: twelve initial marks, 35 queries, all at
different sites. If **all three** inequalities are strict,
a trajectory is tight at the least intercept exactly when
(B,N,V)=(12,35,35) (`tight_iff`). This is uniqueness of the
three numbers, not of the seed or of its pose. The intercept
formula also covers boundary prices; the uniqueness statement
does not assert anything about boundary ties.

## Proof

With R=N−V, use two supporting inequalities:

    11V ≤ 27B+40R+61,        2V ≤ 5B+5R+10.

For R=0 combine the square bound, the pre-existing strict
35-query cutoff above equality, and the eightfold compass
linear bound. For R>0 the 4/5 erasure estimate with the
fixed pivot 2 gives 8V≤18B+36R+101. The Glaze bound is
4V≤10B+7R+23. Nine times the latter plus the former gives
44V≤108B+99R+308. When R=1, integer rounding gives the
coefficient 40. When R≥2 it follows without rounding.

Multiply the supporting inequalities by 5u−2a and 11a−27u
respectively. The coefficients add up to u on V, a on B,
65u−25a on R, and 35u−12a on the constant term. This proves
the sufficient price using only integer arithmetic. Tight
counts in the strict interior follow by perturbing first
the time coefficient and then the mark coefficient.

The dependency chain includes `SnowClear` and `SnowPalm`.
This packet contains no new enumeration or numerical leaf.
Run `bash check.sh` for strict replay and axiom comparison.
