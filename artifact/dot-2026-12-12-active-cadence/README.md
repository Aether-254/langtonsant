# A finite screen for low-phase spacing

Work in `LangtonsAnt.Bilateral.Active.Cadence`. Fix T>0.
`Test T` consists of two precisely scoped obligations:

* At each **positive first visit** of the blank ant before T,
  placing a single black site there on the blank initial board
  eventually yields the standard trajectory, in the sense of
  eventual standardness (not necessarily the blank path).
* For each d from 1 through T, the first T blank reads are not
  identical to the T reads starting at d.

Thus only first visits before T and a marker in the first 2T
blank reads are needed. The first obligation still requires actual
proofs of the indicated eventual behaviors. This packet proves the
conditional reduction, not any particular nontrivial T.

`spacing` shows that any two times in a translating suffix with at
most one active mark differ by at least T+1. No assumption of
standardness or finite support on that suffix is made. A black mark
is active when currently black and queried now or later.

Indeed each such phase has exactly one active site p, at first
contact time t≥T. A gap d=t is impossible: the newly
sampled head would be black. For d≤T and d<t, p is still black
at the second phase and is still queried at t−d. Since the new
phase admits only one active site, **no newly created site can
replace p**. Both blank-prefix comparisons therefore persist for
at least T reads starting at the second phase. This contradicts
the marker at shift d. The common site is tracked in physical
coordinates, even though each tape comparison uses its own
north-facing normalized snapshot.

## From spacing to a source-independent slope

For each source and a fixed verified T, `one` gives a constant C
such that **any** n-step interval contains z cap-one times with
(T+1)·z≤n+C. This also covers nontranslating sources by ActiveSparse.
For a nontranslating source, `two` bounds the **upper Banach density**
of cap-two times by 1/(T+1). The exact quantifiers are: for every natural
H, all sufficiently long intervals satisfy

    H·(T+1)·z ≤ (H+1)·n.

The integer z can count any duplicate-free sample of qualifying
times in [b,b+n). All starting times b share the same length
threshold. This does not claim an additive constant at the endpoint,
nor eventual absence. Otherwise the weighted positive-surplus
construction would project arbitrarily high rates to a single
cap-one core, contradicting its uniform additive bound.

## What positive density would imply

Without any testing assumption, a nontranslating source with
nonzero upper Banach density of cap-two times forces an immediate
singleton translator satisfying the whole early screen of
ActiveSingleton, in particular a nonstandard one. Therefore clearing
every positive first contact before 13952 would give zero upper
Banach density; no full replay is asserted. More generally under
`Floor (k+1)` and k<11, nontranslation implies zero upper Banach
density of cap-(k+1) times. No localization of the marks is needed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSingleton`, `ActiveDensity` and their dependencies. Both
modules are rebuilt and all 18 theorem axiom reports compared exactly.
