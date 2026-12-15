# Tail counts and exponential moments of returns

Namespace `LangtonsAnt.RangePower.Root.Shift.Return`.
Fix any board, a point p and V query times at p in increasing
order. These can be all hits in a window, or any selection.
Write d for the differences between consecutive selected times.
Thus a 4-step return has d=4, not 3. Initial and terminal
incomplete gaps do not count. All d are positive multiples of 4.

## A finite distribution bound

For every natural w let T(w) count the differences d > 4w.
Then `Hits.tail_bound` proves

    V ≤ (2·9^w + 1) (T(w) + 1).

Indeed each run between large gaps meets p at least once in
every block of 4w+1 queries and has at most 2·9^w+1 hits,
by `GapPrice`. This also works on a subsequence: extra,
unselected hits are harmless.

Let M = Σ 3^(d/2). For every integer k ≥ 1 with 9^k ≤ V,

    (16k + 15) V ≤ 4 M.                     (Hits.moment_bound)

In fact one only needs the truncated sum
M(k) = Σ 9^min(k,d/4). The estimate before simplifying is

    (16k + 19) V ≤ 4 (M(k) + 9^k).          (Hits.charged)

The proof integrates the tail count: M(k+1) − M(k) = 8·9^k T(k).
A geometric correction ⌊2V/9^k⌋ accounts for the +1 in the
run bound. The first increment is handled exactly since every
gap is at least four. The logarithmic growth in V concerns
the **average exponential weight**, not the average gap.

## Dynamical consequences

* `recurrence`: a point is recurrent iff for every natural A,
  eventually every prefix has M > A V. In particular a bounded
  average exponential weight per hit precludes recurrence.
* `frequency`: if M ≤ A n for the n queries of the window and
  n ≥ L·9^(⌊A L/4⌋+1), then L V ≤ n. The bound is uniform over
  all points and boards. Thus a common bound per unit *time*
  implies vanishing frequency on any specified window family
  (`vanishes`), not necessarily transience.

There is no finite-support hypothesis, empirical estimate,
or assertion that all orbits are transient. No optimality of
the exponential base is claimed.

## Replay

Use Lean 4.36.0 with compiled `GapPrice` and its dependencies
in an absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Five modules rebuild with warnings fatal. The audit compares
38 declarations with their supplied axiom reports.
