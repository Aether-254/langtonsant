# Subexponential pressure on any finite patch

Write V(p) for the number of queries at site p during one time window.
All boards and all windows are allowed. The terminal pose is not counted.

## Exterior leakage

Let A be any finite list of m lattice sites containing p. Its rim consists
of sites **outside** A sharing an edge with some member of A. If every rim
site has at most K queries (K ≥ 1), then

    V(p) ≤ price(m) · K.

This is `LangtonsAnt.RangePower.Patch.patch_bound`. There is no constraint
on any further site, on the time spent outside, or on re-entries. A need
not be rectangular, simply connected, or even connected. The bound works
for any finite component of the sites with V > K by taking that component
as A. Repetitions in a proposed list count toward m.

The integer price uses k = max { j : j(j+2) ≤ ⌊log₂ m⌋ } (use log₂ 0 = 0):

    price(m) = [32(m+1)]^(⌊2m / 2^k⌋ + 1 + 2^(k(k+1))).

`Guard.pressure` works for any k with the corresponding fee. In particular
`price_rate` and `subexponential` prove that, for every fixed natural r,
eventually price(m)^r ≤ 2^m. The stronger finite estimate holds whenever
k ≥ 16 and k ≥ r.

## Connected high-count sets

* `boundary`: if V(p) > price(m), some rim site q satisfies
  V(p) ≤ price(m) · V(q).
* `cloud`: under the same size threshold, even with no given patch,
  there are m+1 distinct edge-connected sites, including p, within
  Manhattan distance m of p, each satisfying this relative bound.
* `hot`: if V(p) > price(m) · K with K ≥ 1, all these sites can be
  required to have strictly more than K queries.

`Cluster` adds one site at a time along grid edges, recording the order
backwards. It implies both absence of duplicates and the stated radius
bound. At every earlier stage of the construction one applies the
boundary inequality to the original peak p with the **same scale k**
chosen for m. Fees are monotone in size at fixed k. The costs are not
multiplied along the chain, and the selected sites can depend on the
window.

## Proof and replay

The first subthreshold point on a row is at distance at most m, as
the patch cannot be left through a hot rim site. The integrated edge
current thus gives a beam inside A. Its profile uses thresholds
K · [32(m+1)]^i and only sites in A. A change therefore costs one site
of A, not a site of the full trace. The earlier multiscale component
estimate now telescopes using only m drops. No connected-component
search, model fit, or external certificate is used.

Provide the compiled `ProfileGain` packet with public helper lemmas
(64 theorem reports) and its dependencies in an absolute colon-separated
path with Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Five modules are rebuilt with warnings fatal in a fresh directory and
all 32 public theorem reports compared with `axioms.txt`.
