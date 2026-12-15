# Exact quiet lengths and optimal unshifted black-event denominators

Import `QuietExact` and open `LangtonsAnt.BlackCountBound.Sluice.Exact`.
Lean 4.36.0; supply absolute compiled paths for `SluiceMiddle` and
its dependencies to `bash check.sh "$LEAN_PATH"`. The fresh build
compares the complete public theorem axiom audit against `axioms.txt`.
Verify the source manifest with `sha256sum -c SHA256SUMS.txt`.

## Result and scope

For W>0 a window of n **transitions** [a,a+n), a≥W, is quiet if
it charges no black cache miss and no black eviction. There are
n+1 snapshots a,…,a+n; the W-key at t is the read string [t−W,t).
M and E count these two black-only events on the same window.

* `complete`: an n-transition quiet window exists on some board
  iff n≤Q(W). `snapshots` gives n+1 distinct W-keys in such a
  window. In particular Q(W) counts transitions, not snapshots.
* `witness`: an origin/north finite realization with at most
  W initial black sites, all queried in its first W reads, attains
  Q(W) quiet transitions beginning at W. Its next transition at
  W+Q(W) has no miss and evicts exactly one black site.
* `optimal`: for a **positive** integer d, the bound
  floor(n/d) ≤ M+E on all such windows and boards holds iff
  Q(W)+1 ≤ d. `finite_optimal` gives the same equivalence even
  if tests are confined to a=W and finite boards with **exactly**
  C initial black sites for any fixed C≥W.
* `first`, `second`: Q(1)=1 and Q(2)=2. For every W>0,
  1≤Q(W)+1≤TwoWay.cost(W). This packet proves the exact finite
  reduction for every width, not a precomputed table for larger W.
* `signed`, `finite`, `finite_prefix` use the improved quotient.
  Optimality above is for the unshifted event estimate, not for
  inequalities after signed or population accounting or for
  estimates with an additive allowance.

## Why the finite optimization is exact

For a legal W-key x, append the least-ink predictor's guess and
remove the first letter. A predictor error is exactly a black
miss. Test the reversed candidate edge with the same predictor,
comparing to the complement of the old first bit. By the two-way
lemma that test detects black evictions when the forward guess
is correct. The resulting function `duration F x` takes a W-word
and natural fuel F; it does not inspect any hidden past or board.

Actual quiet windows follow this unique successor, but local
acceptance by itself must not be mistaken for realization on an
arbitrary board. `model_initial` uses the minimal realization of
the W-word. Its initially black sites have all been queried at
time W; every black site **then** is therefore in the recent set.
`Stored.no_miss` and `Stored.next` show that this invariant excludes
misses and survives every non-evicting step. Thus every accepted
chain really occurs on the model. It is not merely a path in an
abstract word graph.

`reach W x` uses fuel TwoWay.cost(W), justified by the independently
proved strict quiet bound (`paid`, `limit`); no infinite-loop
assumption is needed. `stable` proves that at any fuel F the
returned duration equals min(F,reach W x). `Q` maximizes reach
over the finite physical tree of all legal W-words. For a proposed
cutoff d use `cutoff`, `certificate`, `long`:

    Q(W) < d  iff  for every legal x, duration d x < d;
    n ≤ Q(W)  iff  for some legal x,  duration n x = n.

Neither test needs evaluation of the larger global fuel.

## Restricted starts

`score` works for any nonempty subdictionary of legal starting
keys (`subset`). For the dictionary at ink budget C, `restricted W C`
is the exact initial quiet length at a=W on finite boards with
**exactly C** black sites (`by_count`, `deadline`). Extra ink can
be placed outside the W+n queried sites without changing the
n-transition test. The restricted score is monotone in C and
saturates at Q(W) by C=W. For a later window the relevant board
is at a−W, not at a.

`listed` and `envelope` price a whole interval by a restricted
score only under the indicated sliding hypotheses: every possible
full block of score+1 transitions must have an eligible starting
key. The initial count alone is not assumed to control later blocks.
