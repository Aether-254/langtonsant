# Uniform finite lookahead for active black sites

Import `SignTraceHunt`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` supplying absolute compiled paths for
`SignTraceLimit`, `FreshPhases` and their dependencies. The seven modules
are rebuilt and the axiom audit is compared. Also run
`sha256sum -c SHA256SUMS.txt`.

## Exact compactness statement, without any periodicity premise

A physical read limit along a set of starts S has arbitrarily late
approximations on S for every finite prefix. Every such limit fails
the active cap k **iff** there exist a lookahead N and cutoff B such
that at every t≥B in S at least k+1 distinct sites black at t are
queried in [t,t+N) (`threshold`). Their first queries relative to t are
black reads. A site is counted once, no matter how often it is queried.
Conversely some cap-k limit exists iff for every N there are arbitrarily
late selected windows revealing at most k such sites (`small_limit`).

The same proof applies to any monotone observation determined by the
first N reads (`uniform`). A counterexample sequence is chosen with
both the starting times and the failing horizons tending to infinity.
A physical limit along these starts contradicts the assumed finite
success on every limit. The converse just uses prefix agreement. The
cutoffs are existential, not an algorithmic estimate.

## Outside an adaptive patch

If every actual read limit has infinite active supply, then given k,m,R,L
one can choose N,B in advance. At **each** t≥B, after excluding any
list X of at most m points, more than k distinct sites remain with all
of the following properties (`every`, `Refuge`):

* The same sites lie outside the moving closed radius-R square at all
  integer cuts t,…,t+L inclusive.
* Each of them is black at t and stays black through its own first
  query i relative to t, where t+L < i < t+N. That read is black.
* The chosen sites can depend on t and X. X need not be fixed from
  cut to cut. No conclusion about persistence after a query is made.

This is a uniform-in-time finite lookahead for each fixed k, not one
N working simultaneously for all k, nor a claimed asymptotic density.

## Application to the separately audited period classifier

The entry point does not import the large classifier. The following is
the direct application of the published `SignTraceCap` adapter to the
one-exception case. Replace `Hunt.exception` by `Hunt.every` with all
four parameters for the full adaptive version.

```lean
import SignTraceCap
import SignTraceHunt
namespace LangtonsAnt.SignTrace.Grid.Local.Limit

example {s : State} (hs : Stable s 104) (hn : ¬EventuallyStandard s)
    (R L : Nat) :
    ∃ N B, ∀ t, B≤t → ∀ q : Point, ∃ p, p≠q ∧ Hunt.Refuge s t N R L p :=
  Hunt.exception (fun z hz => Capped.infinite hs hn hz) R L

end LangtonsAnt.SignTrace.Grid.Local.Limit
```

Here `Stable s 104` allows a separate start for each fixed horizon.
Neither that hypothesis nor the existence of a nonstandard example
is asserted universally.
