# Distinct-site deficit detects a whole reset period

Import `SignTraceQuota`. Namespace `LangtonsAnt.SignTrace.Grid.Local.Quota`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled absolute
paths for `SignTraceAge` and its transitive inputs. Verify with
`sha256sum -c SHA256SUMS.txt`. No new numeric replay.

Fix **P>0** and any fixed starting query a (in particular a=0).
The computable `size s a n` counts distinct queried **sites** on
[a,a+n), not moves or distinct boards. The head at a+n is excluded.
`points` has no duplicates and contains exactly those sites.
`First s a j` tests novelty at j relative to [a,j); for a=0 this
is actual global discovery. No moving-window stability is assumed.

A phase r is a source when there is no persistent positive-offset
coincidence from another phase into r. Let k=`rate s P` be the number
of source phases among 0,…,P−1. It is positive, but not supplied by a
finite observation algorithm. Let Q(a,n)=`quota s P a n` be the count
of source flags in [a,a+n). Q(a,mP)=mk exactly.

### Equivalent tests on any board

* There is a common start T for **whole** reset metric period P.
* For some constant C, arbitrarily large m satisfy
  mk ≤ size(s,a,mP)+C (`whole_iff`, `metric_iff`). Equivalently
  Q(a,n) ≤ size(s,a,n)+C for arbitrarily large n, not necessarily
  aligned. If the metric starts at T, the latter bound holds at every n
  with C=max(T−a,0), by trimming the initial portion just once.
* Every sufficiently late source flag is a first visit relative to a
  (`new_iff`).
* For all sufficiently large n, extending the window by P adds exactly
  k sites (`increments_iff`). A lower bound of k on every such increment
  suffices (`at_least`).

With **finite active supply** these tests are equivalent to existence
of a physical P-translation (`whole_period`, `physical_iff`), possibly
at a later onset. Failure of that translation under this hypothesis
forces Q(a,n)−size(s,a,n) to tend to infinity, without an asserted rate.

### Why a cofinal bound suffices

There are finitely many persistent lines; all are live after one T
and their offsets are bounded by W. The exact ledger
size + missed source flags = Q + first visits at nonsource phases
has the last term ≤T+W, independent of length. Indeed, a late nonsource
has an earlier matching query within W. A cofinal upper bound on
the increasing missed-flag count makes it eventually constant. Thus
all sufficiently late source times are genuinely first visits.

For any phase having an incoming line, take the **greatest** incoming
offset. Its starting phase must be a source: otherwise composing with
an earlier line adds a positive offset, contradicting maximality.
Every sufficiently late query therefore has a representative source
at most W steps back, still matched under the P shift. Equal sites
have equal representatives by novelty, giving forward preservation
of every coincidence, hence the whole reset metric. This does not
assert that an arbitrary finite input realizes the bounded deficit.
