# First-visit turning with a 13/3 penalty per repeat

Import `SnowThirteen`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Thirteen`.

Count queries at times [0,N). Write V for distinct queried sites,
W for the initially white ones among them and R=N−V. Then

    max(3|2W−V| − 13R − 4, 0)² ≤ 36V + 216.

This is `first_colors`; it holds for arbitrary initial boards,
without a cap on R. It improves the coefficient of R from 5
to 13/3 at the expense of a constant, not necessarily sharp.

## Tracking erasure defects

For an arbitrary alternating-turn path write T for the signed
sum of turns (+1 on white), Q for white turns at repeat times
and O for the indicator of an opening white read. Let F count
white-white pairs consecutive in a site's own sequence. Then

    3T − 10R − 8F − 6Q − 2O

does not increase when passing *from* a loop-erased path *back*
to the original, except for a possible loss of two when the
erased knot ends at the last query. In that case the remainder
is simple, so that allowance is used at most once.

The potential is proved on arbitrary intermediate paths, not
assumed physical or color-alternating at each site. Two facts
handle the seams: equal departures consume an extra repeat if
a later query exists; opposite departures at a sign mismatch
force equal incoming neighbors, impossible at a first repeat
unless the knot starts at time zero. The opening term accounts
for that exception.

For physical paths initially F=0, and T+R−2Q=2W−V exactly.
Reflecting the path and complementing the turns gives the other
sign. The simple survivor has at most V queries and satisfies
the earlier sharp-leading-coefficient compass estimate.

## Existence of an affine discovery law

For natural p,q,a with **13q ≤ 16p**, `exists_iff` proves that

    ∃ C, ∀ finite starts with B distinct black sites, ∀ N,
         qV ≤ pN + aB + C

holds iff q≤p or 2(q−p)<a. The same criterion holds if the
initial support is unrestricted and B need only bound V−W
(`active_iff`). On (p,q)=(13r,16r) this is r=0 or 6r<a.

Necessity comes from the previous unwinding spiral family. For
sufficiency, combine the displayed square estimate with
3V≤5R+8B+17 to bound Z=max(3V−6B−13R−4,0) by Z²≤111B+517.
For u=q−p>0, completing the square with 19u gives
uZ≤3B+10u²+13, so the intercept floor((10u²+4u+13)/3)
works. For q≤p take C=0. Neither optimality of the intercept
nor necessity of the slope hypothesis is claimed.

Run `bash check.sh` for strict replay and axiom comparison.
