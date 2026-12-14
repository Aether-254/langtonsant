# One subexponential dictionary across all enclosure record words

Import `RecordGlobal` (or `RecordRigidity` for the common-lag theorem).
Namespace `LangtonsAnt.FinitePassage.Span`. Under Lean 4.36.0, run
`bash check.sh "$LEAN_PATH"` with the absolute search path containing
`RecordEntropy` and its dependencies.

Fix a rectangle covering the initial ink and record one bit per tick:
does the arrival enlarge any of the four historical edges? Define a
word of length n to be `Realized` if it occurs at some starting tick
for **some** seed and such a rectangle.

## Zero entropy of the union

`global_dictionary` covers all realized n-words at once with at most
2^floor(n/k) candidates, for any k>0 and all n≥globalThreshold(k).
In particular `global_zero_entropy` gives p(n)^k≤2^n eventually for
the number p(n) of distinct words **across all seeds, rectangles,
and starts**. There is no pre-witness or nontranslation condition.
The factors may come from unrelated boards, one per factor. This is
stronger than a separate subexponential bound on each fixed run.

The proof is constructive at the level of the dictionary. For any
L,D>0 with 2D≤recordCharge(L) and any nonnegative q, `union_bound`
uses at most

    L · 2^( floor((n+L)/2^q) + (q+1)(floor(2n/D)+4L) )

candidates. This finite upper bound can exceed the trivial bound
at small n. One explicit sufficient scale for the asymptotic theorem
is q=bitWidth(2k), D=8k(q+1), L=2^(2^D), n≥16k(q+1)L.
These thresholds are not intended as efficient search sizes.

## Why the union is still sparse after differencing

* An L-interval with too many records already contains a translating
  witness of positive period P≤L (`dense_inside`, `period_inside`).
  The historical enclosure at its start contains all currently black
  sites, even if the ant has been running for a long time.
* After one full translating block, a record at any phase must persist
  at all later copies (`record_persist`). Some phases can still start
  recording later because of oversized historical boundaries. Equality
  from the first period is not assumed.
* For a given trajectory and L, choose P from the earliest local
  L-witness or use P=1 if none exists. For any multiple Q of P, each
  length-n interval has at most n/D+L losses (1 at t, 0 at t+Q).
  Indeed, before that first witness, each full L-block is sparse;
  after any witnessing block, losses vanish. A boundary block costs
  at most L. The lag choice works for every valid initial rectangle.
* For the lagged XOR word, mismatch count is at most twice the losses
  plus Q. Taking Q=L! yields `mean_rigidity`: a single positive lag
  works for all seeds and intervals to any prescribed mean accuracy.
  Every fixed multiple works with its own endpoint allowance.
* For coding, try only the L possible lags 1,…,L. Encode the first P
  bits plus the n XOR differences with the sparse code. A FIFO recovers
  the original n-word (`Signal.restore_wire`). This avoids a factorial
  overhead in the dictionary bound.

These results concern the one-bit enclosure signal, not the entire
board or turn language. They do not assert that every finite seed
eventually translates.
