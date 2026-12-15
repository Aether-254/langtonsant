# Exact width law for quiet intervals

Import `QuietWidth` and open
`LangtonsAnt.BlackCountBound.Sluice.Width`. Lean 4.36.0.
Run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietExact`, `LagLexicon` and their dependencies. This builds
from scratch and compares all public theorem axiom reports.
Check source integrity with `sha256sum -c SHA256SUMS.txt`.

## Quiet-length growth

For W>0, Q(W) is the exact maximum number of consecutive quiet
transitions beginning with a full history of width W (a≥W).
Quiet means no **black** cache miss or eviction. The n transitions
of [a,a+n) use n+1 snapshots including a and a+n.

* `lower`: for every V>0 and r≥0, Q(V+r)≥Q(V)+r. Hence Q(W)≥W
  and Q(W)−W is nondecreasing. The formula Q(0)=0 is just the
  value of the finite coding convention, not an assertion about
  zero-width cache dynamics.
* `law`: put r=W mod 4 and V=W−r. Then **Q(W)=Q(V)+r**.
  In particular Q(1)=1, Q(2)=2, Q(3)=3. For k≥1, all four
  widths 4k,…,4k+3 reduce exactly to the aligned one; this is not
  an evaluation of Q(4k).
* For restricted initial ink budgets, write Q_C for
  `Exact.restricted`. `restricted_lower` gives
  Q_C(V)+r ≤ Q_{C+r}(V+r) for V>0 and any r.
  `restricted_upper` gives Q_C(V+r) ≤ Q_{C+r}(V)+r for V>0
  divisible by four and r<4. The two budget shifts matter.

## Why the lower bound widens

Take a maximizing finite seed of width V whose initially black
sites are all queried in the first V reads. Rewind it by r actual
ant steps. This creates at most r extra initial black sites.
No white or quiet assumption is made about these prepended
steps. At time V+r every black site lies in the recent history.
During the first r transitions there, any black eviction would
come from a prepended site that was black at time r but never
queried by the following covered prefix, a contradiction. Later,
a wide eviction would imply an earlier narrow eviction. The
stored invariant therefore rules out misses throughout the
extended interval. This proves the lower inequality without
any alignment restriction.

For the reverse inequality at V divisible by four, the lag
identity preserves all miss timestamps and delays evictions
by r. Trimming n quiet transitions to n−r thus gives a quiet
narrow interval. At V=0 use the shallow-stream identity instead.

## Exact unshifted, offset and paired denominators

For W>0, test every board and every a≥V. Write M and E for the
black misses and evictions on [a,a+n). For positive d:

* `optimal`: for any 0≤h≤r, floor((n−h)/d) ≤ M+E for every
  tested window **iff** d≥Q(W)+1−h. Natural subtraction saturates
  at zero. At h=0 this extends the unshifted optimum to a≥V.
* `shifted_optimal`: at h=r this threshold is Q(V)+1.
* `paired_optimal`: count M as before but count evictions instead
  over [a+r,a+r+n). The least d for the full numerator n is
  again Q(V)+1.

The offset inequalities interpolate by integer division; a
single finite width-W quiet witness of length Q(W) certifies
necessity. No optimality for offsets h>r is asserted.
