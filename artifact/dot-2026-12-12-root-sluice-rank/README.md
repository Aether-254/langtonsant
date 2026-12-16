# A spatial rank bound on Hamming area

Import `QuietRank` and open
`LangtonsAnt.BlackCountBound.Sluice.RankArea`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietXor` and its transitive dependencies. It builds fresh
copies and compares all public theorem axiom reports. Verify
sources with `sha256sum -c SHA256SUMS.txt`.

## Conventions

The reference coloring is always the board at time zero. Fix
any state, any snapshot n, and a duplicate-free list xs of sites
that differ from the reference at n. At each i, count only the
sites in this **same fixed list** differing at i. `volume` sums
those counts on [0,2n+3), i.e. snapshots 0,…,2n+2. At 0 the
count vanishes. This is a finite horizon, not an assumption of
future clearing. `hamming` sums the unrestricted distances to
the reference over that interval. Even on infinite boards the
difference set at every finite time is finite.

## Formula

Split xs by the ordered pair of coordinate parities (four hues).
In one hue with m sites, assign each site p radius

    d(p) = max(1, |x(p)−x(head at n)|, |y(p)−y(head at n)|).

Set r(D) = number of sites in this hue of radius at least D.
For ranks j = 1,…,m form

    h(j) = max {D + 2(r(D)−j) : r(D) ≥ j}.

It suffices to maximize over actual radii, with ties counted
together (`height`, `exact_height`). Equivalently, for radii
d₁ ≥ … ≥ dₘ this is max over i≥j of dᵢ+2(i−j). This is the
**least vector** dominating the ordered radii with successive
drops at least two (`admissible`, `minimum`). This minimality
is for the stated constraints, not an optimality claim for
physical ant runs.

`price` sums these heights within one hue. `cost` sums the four
prices. `local_bill` and `global_bill` give

    4 cost ≤ volume ≤ hamming,

including when xs consists of every difference at n.

## A tail bound and an exact comparison

* `spatial`: cost dominates the sum of all radii.
* `augmented`: for each hue choose its own threshold D. With
  m and r=r(D) for that hue, its contribution to cost is at least

      m² + r max(0,D−2(m−r)−1).

  `energy` denotes the sum of the four m². `exact_bill`: cost
  equals energy iff for every hue and every D with r>0,

      D ≤ 2(m−r)+1.

  This is equality for the computed bound, not the measured area.
* `near` and `confinement`: if volume, or even hamming, is
  strictly below 4(energy+B+1), the sum of the four surcharges
  is at most B for **every** choice of thresholds. Every selected
  site has radius at most 2m−1+B, using the size of its own hue.
  `rigidity`, `equality_test` specialize to B=0.
* `example_trace` through `example_area` check a finite seed at
  n=15 with three selected changed sites of one hue of radii
  6,6,2. The sum of radii is 14, and the square bill plus any
  single threshold surcharge is at most 15. The envelope is
  8,6,2 and gives 16, hence at least 64 incidences on these
  three sites during snapshots 0,…,32.

## Why separate maxima can be added

Rank j is active at a snapshot if at least j selected sites
of its hue differ. For any cohort of r≥j sites of that hue
with minimum radius D, the common query phase forces a plateau
of 4D snapshots of height r. The axes attaining the radii may
vary. At most one unit of height is lost in four transitions,
so rank j stays active for at least 4D+8(r−j) snapshots. The
initial zero count and the phase bound place this charge in
[0,2n+3). The best cohort may vary by rank. The sum of the first
k indicators is the count clipped at k, preventing any double
charge (`slices`). Hue classes themselves are disjoint.

These are time sums of site incidences, not pointwise growth,
distinct sites across the horizon, or an asymptotic density.
