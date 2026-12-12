# Quantitative alternative: translation or O(N / log log N) escape

Run `bash check.sh` here with Lean 4.36.0. The check builds only the
small release target and indicated sibling files, then prints axioms for
the public lemmas. Namespace: `LangtonsAnt.FinitePassage`.

Let the initial head and black cells fit in the box of radius R about
the origin, and let r(i) be the L-infinity radius of the head at time i.
Write l(N) = Nat.log2 (Nat.log2 N), with Nat.log2 0 = 0.

* `rate_trigger`: if l(N) · max(r(N)−R, 0) > 6N, there is a translating
  tail with nonzero drift, periodic reads, and onset u and period P with
  P > 0 and u+P ≤ N.
* `nonperiodic_records`: if there is no translating tail, then
  **l(N) · max(r(i)−R, 0) ≤ 6N for every i ≤ N**.
  The logarithm is evaluated at N even for a previously reached record.
* `finite_support_rate`: every finite-support nonperiodic orbit admits
  such an R. No tube, directional drift, or backtracking hypothesis is
  imposed. The one-sided results require only an initially white east
  half-plane and the head to its west.

This is an upper bound in the hypothetical nonperiodic case. It neither
constructs such an orbit nor establishes translation for every seed. The
finite trigger does not classify the translating word or its drift.

## Why two logarithms?

1. Normalize each cut's newest-first east-entry heights by subtracting
   the latest height. Before a passage trigger the nonempty words at
   all previously reached fresh cuts are pairwise distinct at any fixed
   instant, **even after the head has retreated west**. This uses
   `DistinctThrough.reached` in the hull packet.
2. Fix an integer charge k > 0. Level j means j+1 entries. It has a
   list of allowed keys of length at most C(j) = (2k²+1)^(2^j−1).
   C(0) = 1. From one allowed level-j word, prepend a new entry with
   successive height difference in [−k²C(j), k²C(j)], then recenter.
   This makes at most C(j)(2k²C(j)+1) ≤ C(j+1) possibilities.
3. For each cut charge the instants t < N spent in the level-j list.
   Simultaneous injectivity bounds total occupation by N C(j), so at
   most N/k² cuts spend at least k²C(j) instants there. The union over
   j < k costs at most N/k cuts. A cut not in this union can only
   acquire allowed words through length k: between two successive pushes
   the older key persists, and height changes by at most one per step.
4. At most N/k further cuts have k or more entries. The remaining keys
   at time N lie in a list of length at most k C(k−1). Thus any selected
   list of D distinct previously reached fresh cuts satisfies
   **kD ≤ 2N + k² C(k−1)** (`catalogue_bound`).
5. `slack_bound` proves k² C(k−1) ≤ 2^(2^(2k−1)). For l(N) positive,
   k = ceil(l(N)/2) therefore costs at most N in additive slack, giving
   l(N)D ≤ 6N. Rotate to a direction realizing the box radius.

The old finite speed threshold remains valid. This proof uses the
stronger closed-key separation to make its dependence on the target
charge explicitly double-exponential.
