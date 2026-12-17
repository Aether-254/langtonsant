# Sharp quadratic inverse criterion for the maximum

Import `SnowSounding`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Sounding`.

Take the maximum V of distinct queried sites on [0,N) over
finite seeds with exactly B distinct initial black sites.
Assume **2B ≤ N ≤ 8B and V < N**. Equivalently, no such
seed avoids every repeat on these N queries. Put
S = 3V−2N−2B ≥ 0. Then `inverse` gives

    4(8B−N) ≤ 3S² + 32S + 112.

For natural q,a, `threshold` proves there is a natural C
such that every such maximum satisfies

    4q(8B−N) ≤ aS² + C

**if and only if q=0 or 3q<a**. For 3q<a, C=256q²+112q
suffices. The strict boundary matters.

* Balance two spiral depths i+j=m with 2(i²+j²)≤m²+1.
  For short requested lengths an unbroken all-fresh splice
  would already contradict V<N. Otherwise insert a rail, with
  length rounded to give n in [N−1,N+4]. Its surplus 2m at
  n costs at most four units to transfer to N. Taking
  m=floor((S+6)/2) gives the inverse inequality.
* To rule out equality at the leading coefficient, `edge`
  takes j≥3, B=2j²−2j−4, N=4j²−8. The independent winding
  obstruction for all-fresh trajectories forces V<N here.
  The integer gap V≤N−1 then implies
  3S²+8j ≤ 4(8B−N)+123, with j arbitrarily large.

A maximum exists by `Surf.best`. Neither the maximizing seed
nor B and N need stay fixed when moving along this family.
No optimal linear remainder or exact pointwise maximum is
claimed here. Run `bash check.sh` for a strict replay and
axiom audit.
