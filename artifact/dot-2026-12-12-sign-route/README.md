# Directed shortcuts in the observed trace

Import `SignTraceRoute`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Route`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` supplying compiled absolute paths for
`SignTraceAge` and its dependencies. All seven modules are rebuilt and
the audit compared exactly. Verify via `sha256sum -c SHA256SUMS.txt`.

## Edge convention and retention

A query at time i is the position **before** move i. A route from a
to t keeps strictly increasing indices in [a,t); index i is the
actual directed edge from query i to query i+1. The retained endpoints
must meet in space and the route must join the original queries a and t.
An empty route requires those positions equal. No reversed, rearranged,
new, or future edges. For a consecutive visit pair i<j≤t the splice
keeps exactly the old indices (all <i) followed by [j,t), never [i,j).
The suffix is empty if j=t. See `Trace.splice_exact`, `Trace.skipped`.

Assume `Age.FrequentOld s P D`. One fixed D works for every requested
earliest index T and predecessor age A. For every T,A, after a cutoff
B≥T, every b≥B and T≤t≤b+m(A+D) admits a route from some p∈[T,b] to t
retaining ≤m(D−2) edges (`bounded`). Indeed at t>b apply the open D-block
condition at n=t+1−D: a return i<j links i+A+D≤t to t−j≤D−2, j≤t.
Recurse only up to i. Cutoffs, not D, may depend on T and A.

Thus `slow` proves `Slow s`: for every fixed T and multiplier K there
is L such that **all** b≥T and t≥b+L admit p∈[T,b] and a route from p
to t of length ℓ with Kℓ≤t−b. The starting query may precede b; this
is not a claim about shortening a route **from b** with the same L.
Taking b=T fixes the start exactly (`Slow.from`). The fan version also
covers every intermediate j∈[b,t], with the same upper bound (t−b)/K
when K>0. No single route is required to serve all j.

## Spatial and phase consequences

* `Slow.rise`: any integer potential on sites increasing by at most one
  on each observed directed edge [T,t) can rise above its prior maximum
  on [T,b] by at most (t−b)/K anywhere in [b,t], for K>0 and large
  t−b. The threshold is uniform even in the potential.
* `Slow.calm`: the running maximum ℓ∞ radius relative to any fixed
  center o is sublinear. The initial offset is included, not assumed
  zero. `Peaks` (some K gives t<K times this maximum cofinally) is
  equivalent to the same positive-limsup test on current positions.
  Every positive-period translation passes both tests, without a
  supply assumption, so fails Slow.
* `burst_iff`: the exact negation of Slow is cofinally long continuations
  of some fixed T≥0, K>0 where **every** route
  from any p∈[T,b] costs strictly more than (t−b)/K. Under positive
  Stable P and finite active supply of the source, every such Burst
  yields an actual finite-active read limit translating by P
  (`Burst.translated`). This claim is about the limit, not the source.
  It follows because infinite active supply in every limit would give
  FrequentOld by `Age.fixed`. Stable P is per-horizon eventuality.
* `standard_iff` and `peaks_iff` explicitly take `Bridge104 s`, the
  separately verified supplied-limit implication. They give standardness
  iff Stable 104 plus Burst (respectively Peaks) for finite active supply.
  No classifier is rebuilt here. To instantiate with the separate
  `SignTraceCap` artifact:

```lean
import SignTraceRoute
import SignTraceCap

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral.Active
example {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Stable s 104 ∧ Route.Burst s :=
  Route.standard_iff (Supply.of_finite hf)
    (fun hs he => Capped.supplied_criterion.mpr ⟨hs,he⟩)
end LangtonsAnt.SignTrace.Grid.Local.Limit
```

No unconditional stable-period, burst, speed or capture assertion is made.
