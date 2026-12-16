# Union of fixed-reference profiles at multiple centers

Import `QuietRankUnion` and open
`LangtonsAnt.BlackCountBound.Sluice.RankUnion`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietRankEdge` and its transitive dependencies. It rebuilds
in a fresh directory and compares all public theorem axiom
reports. Verify the sources with `sha256sum -c SHA256SUMS.txt`.

## Observations and reference

Fix one run, with any initial board. A `View` is a center time
and a duplicate-free list of selected sites differing at that
time from the **same initial board** at snapshot zero. Different
views may choose different sites. They need not be disjoint,
nested, sorted or even distinct as observations. `pool` takes
the union of the site sets without repetition. `Valid` checks
the assumptions, not completeness.

The data for the profile consist of the observation times and
lists, the **head position at each center**, and the four-phase
clock origin: the initial head's pair of coordinate parities
and whether its initial heading is vertical. No knowledge of
the intervening turn colors is assumed. `next`, `clock` and
`determined` prove the dependence statement: equal origins and
equal observed head positions give the same envelope for the
same views. The phase origin is an input, not estimated here.

## Combining certificates

For each hue C and positive rank j take the **union** of the
intervals stamped by the individual `QuietRankClip` profiles.
An absent rank contributes no interval. `bit` denotes one
observation's membership indicator; `mask` takes their maximum.

* `rank`: a set bit at i has a witnessing observation. Its j
  differences in that hue at i are among the pooled sites.
* `stack`, `merge`, `maximum`: within each hue the active ranks
  are exactly 1,…,load. The combined load is the **maximum**
  of the individual loads in that hue (zero for an empty list).
  The four maximizing observations need not be the same.
* `pointwise`: the sum of these four maxima, `envelope`, is
  bounded by the number of pooled sites differing at i, and
  hence by the complete Hamming distance from snapshot zero.
  This dominates each contributing profile. Duplicate input
  does not add a second charge.
* `window`, `unrestricted`: on any half-open snapshot window
  [a,z), `bill` sums the numbers of covered indices in the
  rank-by-rank unions. It equals the integral of the envelope,
  not necessarily the measured area. `inclusion` gives the
  exact two-list correction, subtracting the sum over times
  and hues of the smaller load.
* `frozen`, `lip`: only the queried hue's maximum can change
  at one transition, and the envelope changes by at most one.
  No multi-center unimodality or single-peak identity is claimed.

## Exact interpolation on short gaps

For each hue C separately, suppose snapshot i is bracketed
by observations at a≤i≤z with z−a≤4, each selecting **all**
differences of C there. At most one query of that hue lies
in the transitions [a,z), so one side of i has no such query.
Both the physical count and the envelope's load for that hue
are constant on that side. `interpolate` recovers the exact
hue count. `exact_at` permits different brackets by hue.

`book s times` uses the complete difference lists. `reconstruct`
gives exact **Hamming distances**, including both endpoints
of a gap of at most four transitions. `collected` gives exact
integrated area on any window covered by such brackets.

The threshold four is sharp for this **uncorrected rank-union
rule** (`sharp`). For the blank seed with only observations at
0 and 5 the rule gives zero at snapshot 1, while the actual
distance is one. The origin is not in either endpoint list:
the first query there is canceled by the fifth. This is **not**
an impossibility result for other decoders with endpoint data;
no claim is made here about reconstructing all site identities,
headings or boards.
