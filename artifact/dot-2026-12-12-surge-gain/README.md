# Faster multiscale range gain

Let n be the number of queries in any window and T the number of
distinct sites queried. Every initial board is allowed. The terminal
pose alone does not count as a query. Set m = floor(log₂ n) and
q = floor(log₂ m), taking log₂ 0 as zero.

In `LangtonsAnt.RangePower.Surge`, for every natural k:

* `scaled`: if **(k+5)² ≤ 2q**, then
  **m·2^k ≤ (q+k+6)(k+2) T**.
* `gain`: if **(k+3 floor(log₂(k+1))+23)² ≤ 2q**, then
  **m·2^k ≤ T**.

Both estimates hold for any proposed covering list, with T replaced
by its length (`scaled_window`, `gain_window`). The previous ProfileGain
cutoff for the second estimate was (k+2 floor(log₂(k+1))+14)² ≤ q.
The new cutoff halves its leading quadratic coefficient. For example
k = 100 now needs q ≥ 9941 rather than 15876. For small k, the earlier
cutoff can still be better.

In the first bound one may take k near sqrt(2q)−5; the extra growth
factor over m is of order 2^sqrt(2q) / q^(3/2). These are distinct
range estimates, not polynomial growth in n or positive drift.

## A finite local estimate

For a patch of t listed sites (repetitions allowed), suppose only that
each adjacent exterior site is queried at most K times, K ≥ 1. Then
each patch site has at most

    [32(t+1)]^E · K,
    E = floor((k+2)(t−1) / 2^(k+1)) + 2 + 2^(k(k+1)/2)

queries (`pressure`). No bound on total exterior time is needed. The
estimate is available for each k, not just asymptotically. Applied to
the distinct sites with K=1 this gives `occupation` and `duration`.

## Proof

The capped component method uses saturation lengths
W_j = 2^(j(j+1)/2). The old lengths were their squares. Each run at
level a earns a cap of 2^j W_j. Advancing from j to j+1 multiplies
the old award by 2^(j+1) and adds 2^j times the length capped at
W_(j+1). A deep gap splits the run into two surviving components
whose previous-scale awards already pay the new cap. A shallow gap
costs a charge only over the top W_j+1 levels of the erased column.

`Permit` allows a common denominator, additional shallow levels and a
separate surcharge for missing witnesses. Here ordinary profile fall
gives a permit with no surcharge. With a one-step reserve the debt per
changed site at the last scale is at most (k+2) W_k. The profile tower
only counts sites in the chosen half-plane. Obtain a witness one row
above the root before telescoping. Reflection with complementation
gives the other half, disjoint even when rows have ties. Finally
cancel W_k and convert the uniform powers to integer logarithms.

## Replay

Use Lean 4.36.0 with compiled `ConeQuarter`, `PatchCloud` and their
dependencies in an absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Eight modules rebuild with warnings fatal. The audit compares 40
public theorem reports plus the ordinary permit construction.
