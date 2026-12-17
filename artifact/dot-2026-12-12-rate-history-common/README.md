# Which periodic observer limits can be realized forever?

Import `TraceHidden`, namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit`. Replay with
`bash check.sh PATH` supplying **TraceMixed** and dependencies.

Assume a translating trajectory with positive period P and drift v.
For a target w of any positive period q, `common_iff` gives

    Common s w ↔ Limit s w ∧ Nonempty w ∧
                  (Mixed w ∨ v.x=0 ∨ v.y=0).

`Common` means a single start under one fixed finite tuple of initial
thresholds gives w forever. `Limit` permits both the observer and the
start to change with the requested prefix length. `Nonempty` means
at least one mark, and `Mixed` means marks of both relative departure
parities. No finite-support assumption is needed given the physical
translation. By `Common.late`, a positive-period target realized on a
single observer is also realized at arbitrarily late aligned starts on
**every** fixed observer (including every legitimate one, when any
exist).

* `advancing` and `Suffix.both`: every nonzero drift component produces
  arbitrarily late marks on its axis. If both components are nonzero, a
  genuine suffix must therefore have ones of both parities.
* `Limit.axial`: for nonzero limits on an axial translation, on every
  fixed box there are arbitrarily late starts t with the actual **full**
  suffix w. At the very same t, the relative offsets of the visible
  parity are exactly those whose displacements use the moving axis:
  horizontal iff v.x is nonzero. Visibility is not an absolute parity
  constraint or a free choice of axis.
* `hidden`: for every two-axis translating trajectory and every fixed
  box, from **each** sufficiently late start, retaining just either
  one of the two relative parities produces an explicit nonzero
  P-periodic limit with no common observer. No least-period claim is
  made for these projections. In the finite-support case both are
  approximable by legitimate observers by `legal_iff`.

This distinction is about one fixed physical trajectory. It is not a
nonoccurrence theorem for masks over other initial boards.
