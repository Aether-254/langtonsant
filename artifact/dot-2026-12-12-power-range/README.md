# Uniform superlogarithmic growth of distinct queried sites

Write T for the number of distinct sites at times 0,…,n−1. Do not
include the terminal site unless it was queried earlier. All boards
are allowed, **including infinite backgrounds**.

Namespace `LangtonsAnt.RangePower`, entry file `PowerRange.lean`.

* `subexponential`: for each positive integer r there is C independent
  of s,n such that n ≤ C · 2^⌊T/r⌋.
* `dominates`: for every natural k, eventually n^k < 2^T, uniformly
  over all initial states.
* `superlog`: eventually T > k · ⌊log₂ n⌋ for every fixed k, with
  the same uniformity.
* `window`: for each k, every sufficiently long interval [t,t+n)
  in **any** trajectory needs more than k · ⌊log₂ n⌋ cells to cover it.
  The interval and covering list may depend on the trajectory.

These are lower bounds on the **range**, not on displacement, speed,
or the number of black cells. They do not imply a polynomial lower
bound in n, or any eventual periodicity claim.

## Proof

For positive integers L,S put D = 2^S and W = S·D. Let V(p) count
visits to p during the chosen interval. The bound in `peak_bound` is

    V(p) ≤ (64L + 8·3^W) · (16L)^(8D·(⌊3T/W⌋+1)) · 4^⌊2T/L⌋.

The `duration` bound multiplies this by T. Two complementary
directions of propagation are needed.

1. Along each row, west-edge current propagates east with an additive
   loss controlled by visits to the north neighbor. Integrating over L
   cells shows that when V(p) > 64L either an east move of length L
   costs a factor at most 4, or a move strictly north and weakly east
   costs at most 16L. Swapping axes gives the other variant.
2. Long moves consume a common potential: remaining north-east weight
   divided by L, rounded down. The total weight span is at most 2T by
   intermediate values. Repeating the short advances, alternately
   strict in one coordinate then the other, builds a chain strictly
   increasing in **both** coordinates. If the displayed bound fails,
   the chain has 4D·(⌊3T/W⌋+1) links and every anchor has V > 8·3^W.
3. By reflecting and complementing the state and using the axial hot
   path theorem, each such anchor starts a north-west unit path of W
   steps through the queried set. Paths may overlap. Neither these
   paths nor the monotone chain assert any chronological order.
4. Take a block of 4D links. If its north-east weight span is less
   than W, every offshoot from the middle 2D anchors leaves the
   enclosing coordinate rectangle. Rank both coordinates by their
   positions among the block's anchors. The vertical-minus-horizontal
   rank gap starts at zero and increases by at most one per step.
   It must attain each d = 0,…,D−1 in the half-open x-slab of this
   block. A single witness of gap d covers at most d+1 middle anchors.
   In every dyadic group h ≤ d < 2h with h = 1,2,…,D/2 a power of 2,
   this costs at least D sites. Thus S such groups cost W sites.
5. Across blocks, disjoint half-open slabs cost at most T and weight
   spans sum to at most 2T. Each block costs at least W in the sum of
   these two budgets, a contradiction. This proves the displayed bound.
6. Take L = 16r, b = 8+r, S = 96rb. The prefactor T and both variable
   exponents cost at most ⌊T/(4r)⌋ binary digits each, up to a fixed
   multiplicative constant. This proves `subexponential`; using r=k+1
   and absorbing the constant gives `dominates`.

## Replay

Supply an absolute colon-separated path containing the compiled
`TimeSites`, `StripMark`, `AxialRectangle`, `DiagonalStripVisits`
and their transitive dependencies under Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script rechecks all ten modules with warnings fatal in a fresh
directory and compares all 41 public theorem reports with `axioms.txt`.
