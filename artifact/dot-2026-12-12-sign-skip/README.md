# Almost full coverage by long consecutive-visit gaps

Import `SignTraceSkip`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths for `SignTracePace` and dependencies. Six modules are
rebuilt and their audit compared. Verify via `sha256sum -c SHA256SUMS.txt`.

## What is covered

Assume Stable P with P>0, finite active supply at the source, and
infinite active supply in every actual read limit. Theorem `supplied`
proves `Covers s P`:

* Choose the earliest allowed start T, minimum gap-start time R,
  gap threshold A and desired fraction parameter K. **Then** some
  length L works for every continuation T≤b, b+L≤t and every shortest
  directed chronological route to t starting in [T,b].
* For each such choice there are ordered, pairwise disjoint intervals
  [i,j), each with R≤i, j−i>A and j≤t. These are genuine consecutive
  visits to a single site (no intervening visit to that site). The
  endpoint phases are Sink at i mod P and Source at j mod P. Sites
  in different intervals need not be distinct.
* Every interval is skipped by that route. Of the t−b edge indices in
  [b,t), at most (t−b)/K are left **uncovered** for K>0. Count only
  [max b i,j) for each interval, so even the possible jump across b
  is credited just once and only for its contribution after b.
  The threshold applies to the full gap j−i, not the clipped length.
  `Flood.certified` and `divergent` provide actual duplicate-free lists
  of omitted indices. The packing may depend on the minimizing route.

## Quantitative source and cutoffs

`all_short` needs only Stable P and P>0. Some fixed W works for
every R,A,K, with a length cutoff allowed to depend on those choices.
Any route from a≤b to t with 3K(W+1)·length≤t−b receives the packing
on a sufficiently long continuation. In particular `optimal` needs
only positive stability and the earlier Route.Slow condition.

For a late wait at one site whose length exceeds W, take its last
visit within W steps of the start and the next individual return.
A short next gap would produce a cumulative gap in (W,2W]. The
stable band through max(2W,A,3KW) excludes that possibility and also
forces the chosen gap to exceed A and 3KW. Its preceding short cluster
costs ≤W in total, not W per short visit. This is repeated on the
remaining wait. Earlier queries cost one startup allowance B, not one
per retained edge: reserve one return after the stable cut for each
earlier site returning at all. No last-visit bound is needed.

`charge` bounds uncovered time by B + W·(number of gaps+1) +
(W+1)·(retained edges), and `Pack.count` allows one clipped gap.
A cutoff of 3·(K·B+2KW) suffices with this B. The proof does not
supply a uniform stable cutoff for all gap thresholds.

For P=104 the optional `standard_or` takes the supplied-limit
implication `Route.Bridge104 s` explicitly (as instantiated from
`SignTraceCap` in the route packet). No classification is rerun, and
no unconditional stability, coverage, or capture is claimed.
