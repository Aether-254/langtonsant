# Record-phase depth-first classifier

The namespace is `LangtonsAnt.DiagonalStrip.Fresh.Search`. This changes
the search itself, not just its cutoff. `bounded W L` searches for a
nonstandard root through total period L and returns an optional word.
It never materializes the previous exponential candidate list.

The main statements are:

* `bounded_iff`: returning `none` is equivalent to every candidate in
  `Fresh.roots W` of length at most L matching the standard cycle.
* `bounded_counterexample`: a returned word realizes a finite-support,
  captured, nonstandard orbit with that precise read stream.
* `full_iff` and `bounded_iff_of_cap`: a sufficient period ceiling gives
  the full fixed-width classification problem. A new ceiling can be
  supplied separately without changing the implementation.
* `width_ten_iff`: using the eight-excursion quotient,
  `bounded 10 631114168693539960 = none` is equivalent to eventual
  standardness of **all finite-support orbits eventually captured at
  span ten**, for either diagonal orientation.

These are equivalences and finite regressions. The full cutoff is still
enormous. It has **not** been run. No universal strip capture is assumed
or proved.

## Why branches can be dropped

1. The six-bit record factor `100001` is used at a genuine leading
   record, not at every occurrence of those bits. In the north-heading
   frame its drift is `(-d,d)`. At the start, all sites `y > x` are
   white, and the forward coordinate `y-x` cannot exceed `2d` through
   the end of the period. `SearchFrame` and `SearchSeed` obtain this
   phase from **any** primitive root, preserving consistency, least
   period, absolute drift, and strip width.
2. `SearchNode` records the current position and direction, extreme
   values of `x+y`, peak `y-x`, reversed bits and a last-write log.
   Every revisit has a forced read. First visits ahead of the record
   line are also forced. Only a previously unseen cell on the unknown
   side can branch.
3. `SearchPrune` rejects an excessive strip span or an empty interval
   for d. This interval accounts for the peak, the minimum feasible
   period and the remaining horizontal and vertical step budgets.
   The latter use an exact heading correction because a closing pose
   must face north.
4. `SearchScan` tests a possible terminal word only at a north-facing
   point `(-d,d)` known to read black, then checks the full primitive
   and consistency criteria. The search tries shorter words at the
   current node before its children; a first witness need not be a
   globally shortest one.
5. `SearchCorrect` proves completeness by following a normalized seed and
   soundness by recovering a checked prefix plus suffix from a returned
   word. Its scalar `numericCap` is proved equal to `Fresh.searchCap`
   without evaluating the earlier list-based drift count.

## Reproduce

Run with Lean 4.36.0 from the repository root:

```
bash artifact/dot-2026-12-12-record-search/check.sh
```

The script checks required sibling modules sequentially in an isolated
build directory. `SearchExamples` includes kernel checks for a productive
standard phase and a small exhaustive regression at cutoff 24. Separate
execution-only guards check cutoff 40 and the two standard rotations
(21 and 31) that pass the record-phase trace test. These regressions are
neither a new minimum-period claim nor inputs to the completeness proof.
