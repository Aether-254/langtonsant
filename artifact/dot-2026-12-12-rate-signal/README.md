# Translation detected by an untagged one-bit signal

Import `RecordPrimitive` for all results or `RecordSignal` for the
equivalence alone. Namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` in Lean 4.36.0 with the absolute
search path containing `PassageEnclosed` and its dependencies.

At tick t observe one bit: does the arrival at t+1 enlarge **any**
of the four sides of the historical enclosure? The initial rectangle
is fixed once, then enlarged by all head poses, including time zero.
No crossing height, side, color or turn is included in this signal.

## Equivalence

For any initial rectangle covering the ink, `repeats_iff` gives:

    The record bit is eventually periodic with a positive period
       ↔ the physical trajectory eventually translates.

For the converse, the all-zero tail is impossible by escape from every
fixed finite rectangle (`later_record`, even without finite support).
A positive-period signal therefore has at least one record per period,
contradicting uniform sparsity in the absence of translation. Neither
the period nor the start time need agree across the equivalence.

## Period arithmetic

Suppose the physical trajectory translates by (x,y) every P steps,
and the record bit repeats every q>0 from another, possibly earlier,
time U. Let D=|x|+|y|. In any q-window starting at or after U,

    P·#records(q) = q·D.

In particular P/gcd(P,D) divides q for positive P. These arithmetic
statements do not require finite support. The two movement axes
alternate. Thus, even though the record bit does not name the axis:

* An odd q forces |x|=|y|.
* For even q, P·#horizontal(q)=q·|x| and P·#vertical(q)=q·|y|,
  so P divides q·gcd(|x|,|y|).
* Always P divides 2q·gcd(|x|,|y|).
* For unequal, coprime coordinate magnitudes and P>0,
  `primitive_signal` gives least positive eventual **bit** period P,
  even allowing a later start. The unequal-magnitude premise matters.

## Cyclic pauses

For an initial ink rectangle, q≥21 and at least q/21 of the q cyclic
starting offsets have 20 consecutive record-free ticks. More generally
`SignalCycle.quiet_rate` removes any fixed additive allowance in a
uniform lower bound for quiet starts. These are statements about
the observed record bit, not an assertion that the full board repeats
or that arbitrary finite seeds are eventually translating.
