# A one-bit recency criterion and fixed-phase simultaneous losses

Import `SignTraceRecall`. Namespace `LangtonsAnt.SignTrace.Grid.Local.Recall`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths to `SignTraceEdge` and its transitive inputs. Verify
`sha256sum -c SHA256SUMS.txt`. No new numerical certificates.

For a word f the observation `Seen f j d` is true exactly if the current
symbol f(j) appeared among the previous d indices, clipped at zero.
Its age is the minimum such lag or ∞ if fresh; time 0 and threshold 0
always give false. Sites use the head before move j; directed arcs use
both head snapshots j,j+1. For d<j the site bit is exactly the OR of
the incoming (j−1) and outgoing (j) arc bits at the same threshold.
The requirement d<j avoids assuming an incoming move before time 0.

* `site_local`, `edge_local`, `shrinks`, `grows`: under **a separate
  cutoff for each d**, either implication between the bit at j and at
  j+P suffices for fixed-horizon reset stability, and is necessary.
  Along each phase a one-way Boolean stabilizes. This does not assert
  that any unbounded increasing sequence of integer ages stabilizes.
* `site_period`, `edge_period`: for finite active supply, a physical
  period P is equivalent to **one cutoff for every d** requiring
  Seen(j,d) → Seen(j+P,d). Thus age(j+P) ≤ age(j), with ∞ greatest.
  A previously fresh symbol may start having a finite age. On each
  phase, either it stays fresh or the least attained finite age after
  the cutoff propagates once reached. This yields eventual exact ages.
  Conversely to forget early indices one discards their immediate
  successors, not all future visits to their sites. `site_geometry`,
  `edge_geometry`, `no_older_iff` give the whole reset comparison
  equivalences without a finite active supply hypothesis.
* Under stability and P>0, either the site or arc cap on the lags of
  **all** consecutive occurrences (including early ones, excluding
  fresh values) is equivalent to the whole reset comparison. The cap
  T+P works once exact ages repeat from T; it is not asserted for the
  possibly earlier cutoff of the weak implication. See `site_cap`,
  `edge_cap`, `Exact.capped`.
* `simultaneous`: for P>0, stable and finite active supply, failure of
  physical period P is equivalent to the following obstruction. One
  fixed phase r<P is cold at sites and at both incident arc phases
  r−1 (mod P) and r: each finite threshold eventually gives false
  there. Yet one fixed offset k=0 (outgoing) or k=1 (incoming) works
  for every B,d: some site return i→j with B<i, d<j−i, j%P=r and the
  corresponding arc return i−k→j−k are both consecutive and both
  ages rise strictly after P more steps. Each original age is j−i;
  the later ages may be finite or ∞. This does not claim monotone
  growth over the full phase nor a cutoff uniform in d.
