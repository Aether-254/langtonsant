# Exact first-use language slices

Import `SignTraceLanguage`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Bridge.Language`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` supplying absolute compiled paths for
`SignTraceBridge` and its dependencies (including ActiveFocus, PrismTree
and SuffixLanguage). Ten local modules are rebuilt in a fresh directory
and their axiom audit compared. Check files with
`sha256sum -c SHA256SUMS.txt`.

## Full futures across starting states

Write L(M) for the number of legal M-read words, computed by the
published physical dictionary `Prism.tree M`. `Soon s M` means every
initially black site ever queried is visited in [0,M); never-queried ink
does not matter. The class includes infinite ambient boards. M=0 means
no active initial black site.

* Every legal M-word has a finite Soon M realization: use the north-facing
  origin model whose initial black list records the black first discoveries
  (`build`, `soon`, `language`). Under the Soon M promise the M-word
  determines the entire read stream, hence all future poses after normalization
  (`predicted`, `posed`). Equal complete tapes preserve every Soon horizon
  by comparing the earliest visit in the common frame (`Match.same`).
  The ambient boards themselves need not agree.
* For N≤M, extend each legal N-word to length M by this canonical model.
  This gives exactly L(N) distinct M-words, the words admitting a Soon N
  realization. The complement `stratum N M` in the legal dictionary is
  exactly the M-words admitting a realization satisfying Soon M but
  not Soon N (`Slice`, `stratum_iff`). It has size L(M)−L(N), also for
  N=M. The `futures` lists enumerate without duplicates **all infinite
  read streams** in Soon M and in this slice, sizes L(M) and L(M)−L(N)
  respectively (`total`, `full`). No cardinality here counts boards.
* `ready N w` checks coverage of the finite recovered model. On a real
  M-tape it tests the original state's earlier horizon if Soon M is
  already promised (`promised`), not on arbitrary unpromised states.
  For M=N+1, the word belongs to the slice roster exactly if the query
  at N is the site's first visit and reads black (`last_bit`, `last_count`).
  For that **state itself** to lie in the slice also requires Soon (N+1)
  (`fresh_black`).

## A single physical orbit

* On any list of distinct times before translation (no positive
  translating period from any listed cut), at most L(M) cuts can
  satisfy Soon M and at most L(M)−L(N) can lie in the slice
  (`charge`, `slice_charge`). Exceeding the respective bound anywhere
  is equivalent to cofinal occurrence (`often`, `slice_often`).
  These are bounds from the exact language sizes, not sharpness
  claims for the number of visits along a single orbit.
* On a nontranslating orbit suppose Soon (run s T) N. For n≥T+N+a,
  failure of a black bracket crossing both strict margins a,b is charged
  at n−a with horizon a+b+1. The number of such distinct cuts is at
  most L(a+b+1), also bounded by min(2^m,⌊14·17^m/10^m⌋) for m=a+b+1
  (`time_cost`, `geometric_cost`). If the bracket exists for b but not
  for c≥b, the bound becomes L(a+c+1)−L(a+b+1) (`reach_cost`).
  In particular the c=b+1 price applies to cuts whose latest such
  right endpoint is exactly n+b+1 (`latest_cost`). These are counts
  after a first-use deadline, not bounds on absolute cut times.
