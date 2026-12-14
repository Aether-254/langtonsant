# Return loops with matched finite observations and local clocks

Namespace: `LangtonsAnt.RangePower.Patch.Loop`. All initial boards are
allowed. V denotes query counts in the specified half-open interval.

## The two criteria

The following are equivalent (`recurrent_iff`):

* p is queried at arbitrarily late times.
* For **every** sequence of lower bounds B(k), finite probe lists K(i)
  and positive integer moduli M(i), one can choose a fixed infinite
  connected order q₀ = p, q₁, … and a sequence of cuts b₀ < b₁ < …
  having all the properties below.

The sites are distinct, each new site touches an earlier one along a
grid edge, and the distance from p to qᵢ is at most i. The cuts partition
a **tail** of the actual run; b₀ need not be zero. At every cut the head
is at p with the same heading. In block [bₖ,bₖ₊₁):

1. Every i ≤ k satisfies V(qᵢ) > B(k) and V(p) ≤ toll(i)·V(qᵢ).
   The monotone toll is the subexponential factor from `CloudBlocks`.
2. The endpoint boards agree on every qᵢ and every probe in K(i), i ≤ k.
3. For each i ≤ k, M(i) divides the block length, the visit counts of
   all qⱼ with j ≤ i, and the visit counts of every site in K(i).
4. Every change in block k+1 occurs at a site not queried before
   bₖ. Thus changes cannot be shared by **nonconsecutive** blocks
   (`LagOne.disjoint`). An adjacent pair can still share a change.

There is an analogous equivalence (`frequent_iff`) for **positive upper
prefix frequency** at p: add the requirement of a fixed L with
block length ≤ L·V(p) on every block. More precisely, arbitrarily long
prefixes with n < L·V(p) suffice for this weak block comparison at the
same L. Conversely, it gives arbitrarily long prefixes with
n < (L+1)·V(p). More generally `Chain.below` transfers every strictly
weaker rational comparison to sufficiently late cuts.

These results are conditional. They do not assert recurrence or positive
frequency for any particular seed. A matched loop here is a return of
the pose and the specified observations, **not** a return of the entire
state. By `Chain.outside` and `Chain.remote`, each of the four closed
quadrants of p contains an odd-visit site, necessarily outside all
currently matched probes. Shared rays mean these quadrant witnesses
are not claimed distinct.

## Arbitrarily many new changes between cuts

For positive upper prefix frequency there is a stronger choice of
the same kind of tail partition. Start with n < L·V(p) on arbitrarily
long prefixes. In addition to B, K, M above, prescribe:

* a positive integer r;
* a finite exclusion list E(m) and natural threshold J(m) for **each
  absolute time m**. There is no growth restriction.

`harvest` retains the matching, cloud, one-block lag and congruences,
now with r·(block length) ≤ (rL+1)·V(p). Thus the cost of the extra
conclusion is at most 1/r in block length per visit. For **every**
pair of cuts bᵢ < bⱼ and every m ≤ bᵢ, there are more than J(m)
distinct cells outside E(m) satisfying all of the following:

* none was queried at a time u < m;
* each differs at bⱼ from its initial color, hence also from its color
  at m;
* each received an odd number of queries on [m,bⱼ).

In particular the Hamming distance of those two cut boards exceeds
J(bᵢ), even if J grows much faster than its argument. On a finite
initial board `black_cuts` makes these cells initially white and black
at the later cut. The witness cells may depend on m and bⱼ. No claim
is made about all snapshots or a lower temporal density. The strengthened
criterion `harvest_iff` is again equivalent to positive upper prefix
frequency when the comparison constant is existentially quantified.

## Proof

Move each chosen prefix endpoint back to its last occurrence of p.
This loses one query, allowing c·n ≤ L·(V(p)+1), with c=1 for frequency
and c=L=0 for recurrence. The additive slack +L cancels on subtraction.
Extract the connected order and thin the sequence of return prefixes,
tracking the nonnegative quota and cloud deficits. To match a bounded
observation exactly, track both its value and its complement in a
constant bound. Increasing both forces equality. A finite board sample
and the heading have such a binary encoding.

Joining consecutive loops preserves the weak comparisons. This lets a
second thinning match arbitrary bounded signals, including signals
depending on the chosen cloud. `Rich.divisible` covers arbitrary finite
lists of additive counters, using the vector of prefix residues in a
single radix code. To obtain the one-block lag, add to request i the
first i sites of the run (with repeats), and skip far enough that the
next index covers the current cut time. `Hamming.quadrant_change` then
forces remote changes despite the growing agreement.

For the Hamming refinement, fix a ball, a lower visit threshold A
and W = rL+1. If all eligible p-returns above A are in the ball,
induction on n gives

    W·V(p) ≤ r·n + W·(A+1) + W·(ball hits).

Here eligibility at time t means r·t ≤ W·(V(p)+1), with V(p) counted
before t. On arbitrarily long prefixes n < L·V(p), the inequality
forces a positive proportion of ball hits, contradicting
`Hamming.ball_sparse`. Hence eligible returns with arbitrarily many
visits can avoid any fixed Hamming ball. Build a roster inductively:
at each new cut avoid the ball around the initial board large enough
for every earlier m up to the preceding cut, using radius at least
m + |E(m)| + J(m). Keep the whole extraction in this roster using
`Screen`. Separation is hereditary under thinning, and discarding the
first m queries and the explicit exclusions leaves the stated gains.

## Replay

With Lean 4.36.0, supply compiled `CloudBlocks`, `HammingCorner`, `HammingMass` and
their transitive dependencies on an absolute colon-separated path.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Thirteen modules rebuild with warnings fatal in a fresh directory and all
53 public theorem reports are compared against `axioms.txt`.
