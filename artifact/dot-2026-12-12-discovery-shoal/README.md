# Two old queries separate late discovery runs

Import `SnowShoal` for the geometric lemma, `SnowShoalRate`
for the rate, or `SnowShoalContact` for the sharpness witness.
Namespace `LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal`.

A discovery is the first-ever query at that site. Count them
in [T,T+n) by G(T,n). All positions refer to the same run.

## The separator

If time t is a discovery and t+1 has a positive-time previous
visit, then t+2 is old (`separated`). Let k+1 be the most
recent previous visit. Its approach k happened strictly before
t. It therefore used the opposite neighbor on the same axis.
Its color was the opposite of the current one (`recent`).
Consequently its departure at k+2 landed precisely on the
site at t+2, and k+2 < t+2 (`locked`).

`Clean s T` means T≥2 and for all times from T onward:
every discovery reads white and every old query has a
positive-time predecessor. The latter condition accounts for
the initial head even if its first positive return is white.
Every finite start is eventually clean; no return to the
initial head is assumed.

## Five ninths

`tile` consumes one of O, FOO, FFOO, FFFOOO, FFFOOFOO,
FFFOOFFOO or FFFOOFFFOOO, where F is fresh and O old.
Gust forces the additional old hit after a pair of triples.
Each block satisfies 9G ≤ 5n, every partial block 9G ≤ 5n+14.
Thus `rate` gives **9G(T,n) ≤ 5n+14** on all clean windows,
and `eventual` supplies a cutoff for every fixed finite seed.

`sharp` proves 14 is the least offset at this slope over
finite clean windows, even with an arbitrarily large uniform
lower bound on T. On the even line with B>0 marks, T=8B+5
is clean and G(T,8)=6. The seed varies; sharpness of the slope
or of a seed-dependent eventual offset is not asserted.

Run `bash check.sh` for strict replay and axiom audit.
