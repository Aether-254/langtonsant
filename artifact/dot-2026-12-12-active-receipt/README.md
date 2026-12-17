# A weak two-block certificate and exact terminal reduction

`LangtonsAnt.Bilateral.Active.Receipt`. Take samples of distinct
timestamps, in any order, at which a chosen predicate holds.
They need not include every hit. The two-block condition
`Paired E q Q B` requires B>0 and, for any two consecutive
B-blocks with x and y sampled hits respectively, either

* Q·y ≤ q·B, or
* Q·(x+y) ≤ q·(2B).

## Terminal reduction

In any sample in [b,b+n) with n≥2B remove the **last** B or
2B positions using this disjunction. Both fit. The retained
interval starts at the original b; its sample keeps exactly the
sampled times it contains. `Paired.reduce` iterates to a prefix
[b,b+m), with m<2B and n=m+d·B. The excess Q·hits−q·length
does not decrease. Zero length is allowed and has zero hits.
Thus for any intercept D, checking Q·hits≤q·length+D on lengths
below 2B suffices for all lengths. In particular 2BQ suffices.

When Q>0, the same B works at every slope z/P≥q/Q by integer
cross multiplication (`Paired.up`); the actual retained prefix
can depend on the slope. No assumption about the starting phase
or finite support enters the argument.

## Matching an attained rate

A mark is active if black now and queried now or later. The true
hit is having at most k active marks. The visible hit looks only
M steps ahead from each time, including the current query.
For q>0, `best_iff` equates `Best k q Q` with an attained lower
witness `Pair k q Q` (normalized finite immediate translator with
q sampled hits in its Q positions) and a visible two-block
condition for some B,M. The latter test still quantifies over
all sources, so this is not yet an executable search result.
`probes` supplies common B,M for all larger lookaheads and all
higher slopes, for both true and visible hits. The cutoffs are
existential; no positive rate is presumed at every cap.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveBilling` and its dependencies. Both modules are rebuilt
and all 15 theorem axiom reports compared exactly.
