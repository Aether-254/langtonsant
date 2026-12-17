# A second inverse contact and two consecutive volume plateaux

Import `SnowCape`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Cape`. The forward
objective V(B,N) is the maximum number of distinct query
sites in [0,N) over starts with exactly B initial black sites.
Its inverse H(B,R) is the maximum length with at most R
repeat queries. The optima are attained; B may be zero.

## The second contact

For every B, the even line contains just (−2j−2,0), 0 ≤ j < B,
and starts at the origin facing north. `block` proves that at
each j ≤ B, query 8j+12 is a first visit to (−2j−2,0), and
reads black exactly for j < B. In particular, every initial
mark is visited; none is padding. The next mark is **absent**.
The two old queries and three discoveries after the final
ready pose give V = 6B+10 at length 8B+13 (`five`, `contact`).

Spill's reserve inequality 2H ≤ 5R+6B+11 proves optimality:
`peak` gives **H(B,2B+3) = 8B+13**. By `Beacon.Last.forced`,
query 8B+13 must be a repeat on the same line; `plateau` thus
also proves **V(B,8B+13) = V(B,8B+14) = 6B+10**. This does
not assume an extra discovery beyond the five-query fragment.

## Local chart and price comparison

For 0 ≤ r ≤ 7 the maximum at N = 8B+8+r is

    6B + 7 + floor(3r/5),

except that it may be one less at r = 2 or 7 (`chart`,
`exact_win`). For these two respective exceptions take
R = 2B+2 or 2B+4. Then H(B,R) is N or N−1 and
V(B,N)+R = H(B,R) exactly (`binary`). No choice between the
alternatives is made here.

On R > 2B with natural q,p and 5q ≤ 2p, Spill gives a
maximizer of qH−pR at R = 2B+1. The new point R = 2B+3 ties
it **iff 5q = 2p** (`tie`), including q = p = 0. This does
not exclude other ties on the boundary.

All new proofs are symbolic, using the existing rail opening
and reserve certificate. Run `bash check.sh` for strict replay
and axiom audit.
