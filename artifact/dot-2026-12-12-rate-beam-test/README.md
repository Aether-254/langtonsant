# Total finite test for the binary record signal at a fixed onset and period

Entry point `import BeamReader`. Supply `BeamMass.olean` and its dependencies
to `bash check.sh PATH`. Namespace `LangtonsAnt.FinitePassage.Pulse.Beam`.

`detects_iff` proves that for every view v whose fixed rectangle contains
the initial ink, the Boolean `detects v T q` is true iff
`Span.SignalCycle v.s v.a v.b v.c v.d T q`: at **every** departure t≥T the
growth bits at t and t+q agree. The running edges include the initial head
automatically. The check does not require a previously known physical
translation. A negative result excludes only this T and q, not later
onsets or other periods. For q=0 the comparison is reflexive by definition.

For q>0 write D=floor((q−1)/2), N=2^(2qD). Put
R = T+q+2q²+1+2q(2N+D). `Fits` compares each T≤j<R with j+q. Thus the last
possible observed departure is R+q−1 (its arrival is state time R+q).
The check also uses finite read and position data within this horizon:

* Require a mark at T+d with d<q. Every infinite positive signal period
  has one, since the head cannot be confined to a fixed finite rectangle.
* At times T+d+2q(q+i)+1 for 0≤i≤N, consider the next 2qD read bits.
  Two names coincide, say i<j. The comparison window supplies the
  progression of marks required by the one-axis pump. This yields actual
  physical translation from U=T+d+2q(q+i)+1 with period P=2q(j−i).
* Require exactly the measured L¹ displacement from U to U+P in marks
  during the **next** P departures [U+P,U+2P). `two_blocks` places their
  arrivals at or before R. By `BeamMass` this is equivalent to the exact
  record P-clock from U+P. The finite comparisons then extend the proposed
  q-clock all the way back to T and forward indefinitely.

`Fits.test` proves that **any** marked d and matching pair within bounds
can be used, not merely a specially selected one. The reference Boolean
uses bounded searches for simplicity. This is a finite specification, not
a practical large-q implementation; no enormous instance is executed.
The observed binary prefix alone is not asserted sufficient.
