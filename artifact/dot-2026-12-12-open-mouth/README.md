# Open-pocket crossings and relative occupation

Consider any n moves of Langton's ant. Place a horizontal cut between
rows Y−1 and Y and choose **any** W-column by H-row pocket immediately
above it. Count positions at times 0 through n−1, with multiplicity:

* A is the number on or above row Y.
* K is the number on or above Y **outside** the pocket. Thus K counts
  side misses as well as visits beyond the top.
* C is the number of moves crossing the cut, in either direction.
  The final move counts, although its endpoint is not queried.

There is **no restriction or charge for time below the cut**, even
between repeated entrances. No support, color, or heading assumption
is required. With e = max(1, ⌊(W−2)/2⌋), the checked bounds are

    C ≤ (22 K + 47) (4H + 1)^e,
    A ≤ (11 K + 24) (4H + 1)^(e+1).

For W=5 the sharper inequality C ≤ 12H + 2 + 22K is available.
When K=0 the bounds apply for arbitrarily many excursions below Y,
not just to one uninterrupted stay in a rectangle. When the upper
side is visited infinitely often, visits outside every finite pocket
on that side must also occur arbitrarily late. If the upper side
alone is confined to a fixed strip, the walk must then reach
arbitrarily high rows.

## Proof

1. Reuse the damaged-row price from strip-leak. Each completed pair
   at the top boundary consumes a separate upper-side query. Counting
   these as misses closes the recurrence even without a ceiling.
2. Toward either side wall, the localized axial-current estimate
   applies after a quarter turn. Every point on the relevant outer
   walls is visited at most K times. Summing individual depth costs
   over each side layer reduces the problem to the five-column core.
3. A visit to one row uses one of its two adjacent cuts, except
   possibly for the initial virtual arrival. Summing the resulting row
   bounds over the H rows yields the estimate for A. This controls
   relative occupation, not a global return-time cutoff.

Namespace `LangtonsAnt.Mouth`: `five`, `through`, `confined`,
`occupation`, `relative`, `forced_spill`, `late_miss`, `half_strip`.

## Verification

Use Lean 4.36.0 with `StripLeakBound`, `AxialEscape` and their
transitive dependencies precompiled:

    bash check.sh <absolute-precompiled-LEAN_PATH>

The script uses a fresh temporary directory and compares printed
axioms with the bundled log.
