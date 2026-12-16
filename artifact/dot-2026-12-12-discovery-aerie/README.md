# Two adjacent starts determine a larger price region

Import `SnowAerie`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Aerie`.

For natural p,q,a write u=max(q−p,0). Assume

    27u ≤ 11a,      2a ≤ 5u,      81u ≤ 2p+31a.

The last inequality is a **sufficient** time restriction for
this formula. No necessity is asserted for the selected region.

For every natural C, the following are equivalent:

1. qV≤pN+aB+C for the number V of different queried sites
   in [0,N) on every finite board with B initial marks.
2. 35q≤35p+12a+C and 35q≤36p+11a+C.
3. C≥max(0,35u−12a)+max(0,a−p).

These are `cards_iff` and `optimal`. Both inequalities in
item 2 are necessary without restrictions on coefficients.
Their witnesses are the old twelve-mark Palm and the eleven-mark
state one query earlier, both with V=35. There is no new scan.

If all three regional inequalities are strict, the complete
maximizing **counts** (B,N,V) at the least intercept are
(`tight_iff`):

* (12,35,35) if a≤p;
* (11,36,35) if p≤a.

Both count triples occur when a=p. We do not classify further
ties on the outer boundary of the stated region.

## Interpolation

For R=N−V>0 combine the previously proved

    11V ≤ 27(B+R)+61,       4V ≤ 10B+7R+23

with weights 2(5u−2a) and 11a−27u. Pay the first repeat
separately, then absorb each remaining repeat using
81u≤2p+31a. When this inequality is strict, each further
repeat costs at least one unit in the doubled comparison.
For R=0 the previous twelve-mark price applies directly.

Run `bash check.sh` for strict replay and axiom comparison.
