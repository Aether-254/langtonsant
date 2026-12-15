# Predict for every initial black count at once

Import `BucketBands`, namespace `LangtonsAnt.Oblique.Clock.Bucket`.
The input includes a list xs of observed read bits and a max-norm
radius bound R about the initial head. Positions and headings may
vary. Both outputs are **half-open** intervals of counts: (a,b)
represents a≤N<b; (0,0) is empty.

* `forecast R T P xs`: after T+P or more observations with P>0,
  the intervals give all N admitting a translation with period P
  from T, and all N admitting a failure of that property.
* `family R T K xs`: after T+2K or more observations, the same
  pair answers for some positive period at most K. K=0 is allowed.

The first interval is positive, the second negative, and they may
overlap. An impossible tape yields two empty intervals. A singleton
feasible count under these hypotheses has exactly one verdict.
For observations shorter than these thresholds see the per-count
`BucketForecast` procedures.

## Why there are no holes

The endpoints here are those of the **full feasible count set**,
before imposing any period. In an R-square of area A with b black
and w white first visits, these endpoints are b and A−w. Agreement
of a minimum and a maximum realization on the entire read tape
implies every queried local site is already known. Consequently,
whenever all positive completions have one common read tape and
the property depends only on reads:

* An endpoint cannot admit both a positive and a negative.
* If both endpoints admit a positive, there are no negatives.
* Otherwise, every interior count admits a negative. The negative
  interval misses at most one endpoint of the feasible set.

This argument does not claim all negative tapes coincide. For
the lag and family properties the required uniqueness of positive
read tapes follows from one- and two-block agreement. In a family
all viable lags yield the same positive interval. Only the first
viable one is needed.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay,
axiom audit and example outputs.
