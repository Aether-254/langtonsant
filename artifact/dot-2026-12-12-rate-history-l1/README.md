# Exact L¹ ledger for changes of historical box

Entry point `import HistoryTransfer`; namespace
`LangtonsAnt.FinitePassage.Span.History`.
Replay with `bash check.sh PATH` supplying **PassageRecords** and dependencies.
This packet has no numerical instances. It needs no enclosure, finite
support, drift, recurrence or eventual-translation assumption.

For one unmodified trajectory s, compare arbitrary supplied boxes
p = (a,b,c,d) and q. The **running fronts** at t contain the supplied
thresholds and the head positions at times 0,…,t. In particular the
initial fronts at time zero are
`(min a x₀, max b x₀, min c y₀, max d y₀)`; they need not be the raw
supplied tuple. Write D(t) for the sum of absolute differences of the
four signed running fronts. A recorded bit at departure t uses the
arrival at t+1.

* `payment`: D(t) = D(t+1) + [the two record bits differ at t].
  A cardinal step leaves one projection fixed for **both** observers.
  On the other axis both old intervals contain the current head. Only
  the same extreme can expand; if it expands for just one observer,
  its separation decreases by exactly one, and otherwise the distance
  stays constant. There is no double charge concealed by a Boolean OR.
* `window`: for every T and n, Hamming distance on departures
  T,…,T+n−1 plus D(T+n) equals D(T). `index` and `injective` assign
  each discrepancy a distinct positive charge D(t) at most D(0).
* `total`: the **entire** future discrepancy set has a finite,
  duplicate-free offset list. Its size is the starting distance minus
  the eventually constant residual distance, and is bounded above by
  `gap p q`, the raw four-threshold L¹ difference. The residual may
  be nonzero: agreement of record bits need not be equality of boxes.
* `same_origin`, `aligned`, `common`: eventual comparison with any
  reference signal preserves its original time origin. For a periodic
  comparator all sufficiently late whole-period displacements work.
  Two periodic descriptions of potentially different positive periods
  at the same original phase agree literally, not merely up to rotation.

These are counts and eventual statements, not a bound on the elapsed
time of the last disagreement.
