# A monotone endpoint for active first uses

Import `SignTraceTicket`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` supplying absolute compiled paths for
`SignTraceLanguage` and its dependencies. Seven local modules are rebuilt
in a fresh directory and their axiom audit compared. Check files with
`sha256sum -c SHA256SUMS.txt`.

## Definitions and updates

At cut t, just before the query, each currently black site that is ever
queried at or after t has exactly one ticket: its **first** such query j.
The relation `Due s t j` includes j=t for a black current read. The
absolute endpoint A(t) is t if there are no tickets, otherwise one past
the largest j (`At`). A exists at any one cut iff `Supply` holds, i.e.
only finitely many initially black sites ever get queried. Under Supply,
`front hs t` denotes A(t). In particular finite support suffices and no
pointwise transience is required. A(t)−t is the least N with
`Soon (run s t) N`. This is **not** the last-contact deadline of
`SignTraceDelta`; when that exists it dominates A(t) (`compare`).

* Every ticket due strictly after t survives the step. A black read
  removes **only** the ticket due at t, and A(t+1)=A(t), even if the
  resulting ticket set is empty (`black`, `on_black`).
* A white read with next visit j to the same site adds precisely the
  ticket due at j; A(t+1)=max(A(t),j+1) (`white`, `on_white`). With
  no return A(t+1)=max(A(t),t+1).
* The absolute endpoint is nondecreasing. A **record** means
  A(t+1)>max(A(t),t+1), not merely A(t+1)>A(t). This is equivalent to
  a white departure with next visit j beyond every old ticket, i.e.
  j≥A(t) (`leap`, `Record.start`, `Record.finish`). The return reads
  black; the visit gap is a positive multiple of four. Merely advancing
  the empty-window start is not a record.

## Divergence and counts

Under Supply, a positive translating period exists iff A(t)−t is
uniformly bounded (`dichotomy`); on such a tail A(t+P)=A(t)+P. In its
absence the relative horizon tends to infinity at **all sufficiently
late cuts** for every fixed threshold (`growth`), by the actual
first-use criterion from ActiveFocus. For M≥N, distinct times with
N<A(t)−t≤M then number at most L(M)−L(N) where L counts legal read
words; at most L(M) cuts have delay ≤M. These counts do not bound
the latest such time.

Also under Supply, no positive translating period is equivalent to
records of arbitrarily large visit gap occurring arbitrarily late
(`records`); in fact every sufficiently late record has gap greater
than any fixed M (`long`). `next_up` finds a first strict rise before
the current endpoint with any fixed amount of time to spare, at
sufficiently late starts. None of these statements says that the
single-step increments A(t+1)−A(t) themselves are unbounded, or that
there is a record on every late step.
