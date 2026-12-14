# One connected cloud across windows and consecutive blocks

Write V(p) for the number of queries at p in the window [T,T+n),
excluding the terminal pose. The initial board is arbitrary. Main
namespace: `LangtonsAnt.RangePower.Patch`.

## Fixed order and subexponential comparison

Let F(T,n) describe any family of windows. Suppose V(p) is unbounded
on F for one fixed p. Then a single infinite sequence of distinct sites
q₀ = p, q₁, … can be chosen, **independent of the window**. Each new
site is a nearest neighbor of some earlier one, so every finite prefix
is edge-connected and qᵢ has Manhattan distance at most i from p.
The sequence need not be a walk. In one sequence of windows from F,
for every k, all i ≤ k simultaneously satisfy in window k

    V(p) ≤ toll(i) · V(qᵢ).

The k-th window can be required to have V(qᵢ) above any prescribed
B(k) for all i ≤ k. In window k+1 these counts, including the newly
selected site, exceed (k+3) times the entire length of window k.
See `Unbounded.order`, `Unbounded.sample_above` and `Samples`.

The monotone integer toll is the minimum over all j ≥ 0 of the patch
fee at size i:

    [32(i+1)]^(⌊2i / 2^j⌋ + 1 + 2^(j(j+1))).

In particular toll(i) ≤ price(i) and, for every fixed natural r,
eventually toll(i)^r ≤ 2^i. Costs do not multiply over the successive
extensions. At each stage, the patch inequality for the original p
gives an exterior neighbor, and the finite rim allows a fixed neighbor
to be retained on a subfamily where V(p) is still unbounded.

## Recurrence and upper frequency

* `prefix_iff` identifies unbounded prefix counts with recurrence.
  `recurrent_order` specializes the preceding conclusion to prefixes;
  every selected site recurs in the actual orbit.
* In namespace `LangtonsAnt.Occupation`, suppose n < L·V(p) on arbitrarily
  long windows in F. Then `Frequent.connected` yields one common sequence
  in F on which n < L·toll(i)·V(qᵢ) for all i ≤ k in window k.
  `Frequent.connected_lines` also retains, on the very same windows,
  a fixed site zᵢ for each of a countable list of prescribed rows or
  columns. Its strict bound n < budgetᵢ·V(zᵢ) uses the original line
  budget from `PeakTogether`, not the connected toll.

## No gaps, no inflation of the comparison factors

The following claims concern recurrence or **prefix** upper frequency,
not an arbitrary window family. The whole half-line is partitioned at
strictly increasing integer cuts b₀ = 0 < b₁ < ⋯. In block [bₖ,bₖ₊₁)
the first k+1 cloud sites retain V(p) ≤ toll(i)·V(qᵢ).

* `recurrent_blocks`: if p recurs, each of these sites gets more
  than B(k) visits, for an arbitrary prescribed function B.
* `frequent_blocks`: if n < L·V(p) on arbitrarily long prefixes, each
  block can have length n > B(k), with n ≤ L·V(p), and simultaneously
  n ≤ budgetᵢ·V(zᵢ) for all i ≤ k, for the requested lines above.
  The absolute frequency comparisons are now **weak**, not strict.

Subtraction of two valid prefix inequalities would not by itself be
valid. Instead `diagonal` extracts a subsequence on which increasingly
many nonnegative right-minus-left deficits cannot decrease between
successive cuts. For a single coordinate take successive minima over
tails. Nest those subsequences over the coordinates, then diagonalize
with arbitrary lower bounds on index gaps. The generic `partition`
lemma subtracts the prefix counts only after this thinning. Additivity
makes the resulting comparisons exact on each half-open block.

These are conditional statements. They do not assert that any given
seed has a recurrent or positive-frequency point, or that the bounds
hold on all windows or all prefixes.

## Replay

Use Lean 4.36.0 with the compiled `PatchCloud`, `PeakTogether`,
`MeshGap` and their transitive dependencies on an absolute
colon-separated import path.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script strictly rebuilds seven modules in a fresh directory and
compares all 29 public theorem reports with `axioms.txt`.
