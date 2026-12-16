# Exact active-ink transfer and a further integer slope range

Import `SnowFareActive`. Namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Fare`.

## Every fixed intercept transfers exactly

For all natural p,q,a,C **without any slope restriction**,
`active_exact` proves equivalence of:

* qV ≤ pN+aB+C on every finite initial board with B distinct marks;
* qV ≤ pN+a(V−W)+C on every initial board, even of infinite support.

Here V counts distinct queried sites and W the distinct initially
white sites in [0,N). The same constant C occurs on both sides.

`trim s N` keeps exactly the initially black sites among those
queried. The list is duplicate-free. Starting at the same pose,
the trimmed finite state has the same reads through N−1, the
same positions and headings through time N, the same equality
pattern of positions and first visits, and the same counts at
all these prefixes. On every site queried in [0,N), the board
values agree at all times 0 through N as well. No agreement is
claimed on discarded sites or for future updates.

## Integer enlargement of the existence criterion

Write u=max(q−p,0). With both 5u≤3p and 5u≤p+4,
`mixed_iff` gives existence of C iff q≤p or a>2u. This includes
the 5/6 range but also some additional integer coefficient pairs.
It is not a statement about all lower slopes.

To see the integer effect, put t=max(5u−p,0) and l=10u−3t.
Use t copies of 3V≤5R+8B+17 together with l copies of
V≤2B+5R+Z, where R=N−V and Z=max(V−2B−5R,0). Since 2t+1≤10,
the active-ink coefficient gained by absorbing lZ is still at
most 2u+1 after division by ten. For q>p, one admissible
intercept is floor((3l²+72)/10).

Run `bash check.sh` for strict replay and axiom comparison.
