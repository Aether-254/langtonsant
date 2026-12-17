# A seven-column budget and the 2/3 discovery-price endpoint

Import `SnowRebateFinal`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate`. Over [0,N), let V
be the number of distinct queried sites, W those initially white,
R=N−V and D=|2W−V|. The geometric bound is for every board.

## Quantitative laws

* `first_colors`: for every natural r there exists X with
  X²≤4V+24 and 4rD≤4r(X+2R+14r+8)+5N.
* `separate`: D≤2R+8+X+E with X²≤4V+24 and E²≤70N+196.
* `square`: 2(max(0,D−2R−8))² ≤ 40V+175N+730 ≤ 215N+730.

An expensive cut has a ring with the entrance proved in Collar.
Two arcs of a closed turning path give 4|Δy|≤L, where L is the
ring length. A six-query interval around a visit to the starting
column stays within three columns on each side. Thus for L<4r
the local credit can be restricted to seven columns and vertical
radius r. For L≥4r the worst uncompensated cost is five. There
is at most one terminal allowance of one, since a terminal cut
leaves a simple path. These statements apply to the transformed
paths without assuming they remain physical.

To remove r, first replace the possibly radius-dependent X by
the largest integer satisfying the common square bound. For the
remaining excess E, choose r=floor((E+14)/28) and use |28r−E|≤14.
This avoids interchanging a universal and existential quantifier.

## Price consequence

For natural p,q,a satisfying 2q≤3p put u=max(q−p,0). There exists
a natural C such that qV≤pN+aB+C for every finite start with B
initial marks and every N **if and only if** q≤p or 2u<a. The same
criterion holds on arbitrary boards when B need only cover the
initially black sites among the V queries (`exists_iff`,
`active_iff`). At p=2u,q=3u this explicitly includes u=0.

For the nontrivial branch a sufficient C is 204u²+8u+5, not
claimed minimal. `SnowRebatePrice` proves only the arithmetic
implication, including the zero case; `active` in the final
module supplies its premises using r=12u. The strict necessity
comes from the earlier all-fresh spiral family.

Run `bash check.sh` for a strict replay and axiom audit.
