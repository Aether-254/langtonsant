# A sharp transient discrepancy bound for arbitrary limit words

Import `RepriseSharp` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise`).
Replay with `bash check.sh PATH` supplying **NoisyLatch** and its
dependencies. No search or simulation is run.

Assume a physical translation with positive period P and displacement
v. A limit word w is any infinite Boolean word whose every finite
prefix is realizable exactly on the given trajectory. The start and
initial observer thresholds may vary independently with length;
they need not be bounded or enclose the ink. **No periodicity or
recurrence is assumed of w.**

* `delay`: after one common H independent of w, when a parity lane
  first shows a 1, the entire lane from there on repeats at offset P.
  In particular all late disagreements w(i)≠w(i+P) are 0→1.
  `tail_member` makes every limit eventually P-periodic, and
  `recurrent_cycle` restores period P from the start whenever each
  prefix occurs arbitrarily late (no bounded-gap premise).
* `drift_cap`: write panel(j) for the number of marks on [j,j+P)
  and turns(j,n) for the number of P-shift disagreements at
  i∈[j,j+n). For all j≥H and all n,

      turns(j,n) + panel(j) = panel(j+n) ≤ |v|₁.

  Thus even an arbitrarily long comparison has at most |v|₁ late
  mismatches, at most four on a standard highway.
* `sharp`: on this **same trajectory**, for any z, any j and any
  minimum start A, one can choose b≥A and a single observer p
  enlarging z such that its word is zero before relative index j+P,
  agrees with z thereafter, and turns(j,P)=|v|₁. Use the historical
  fronts of z at b+j+P as the new initial thresholds. Legitimacy
  is preserved if z encloses the initial head and ink.

The saturation time for both visible parity lanes can depend on w;
there is no common, observer-independent deadline for all late
P-shift disagreements to disappear.
