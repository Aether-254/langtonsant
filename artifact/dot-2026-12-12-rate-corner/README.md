# A conditional two-note obstruction for exact record spacing

Source only. From a directory containing the earlier odd-spacing packet's
compiled dependencies (`OddTwentyThree.olean` and its transitive imports),
run `bash check.sh "$LEAN_PATH"` with the Lean 4.36.0 toolchain. The check
rebuilds each file in a temporary directory, treats warnings as errors,
and compares the ordinary axiom logs. No numerical candidate is imported.

All statements are in `LangtonsAnt.FinitePassage.Pulse.Corner`. The events are
departures that enlarge the historical bounding rectangle, not first visits,
read bits, or translations. The time immediately *after* such a departure
is the arrival used by an interval.

* `Barrier.exclusion` turns a trail obstruction of length n+1 for an odd
  spacing q=2m+1 into a contradiction from 2q+n+2 consecutive exact gaps.
  The first 2q gaps suffice to grow both spans; a rotation and at most one
  further drop normalize the active sides to east then south.
* `Interval.cone` and `Interval.lag` restrict the two coordinates by remaining
  travel time, and the initial lag by parity and the first forced turn.
  A note reads and writes a 16-stride grid whose coordinates are 1+xMax−x
  and 1+y−yMin. For m≤12, every accessed site is represented. `inspect_sound`
  takes an arbitrary actual interval and an admissible next arrival; a
  successful scan must have accepted a note valid on that very trajectory.
  Its path-word lookup key is not presumed unique or even meaningful.
* `Holds.unchanged` states on every grid slot that an unknown output bit
  is preserved. `Holds.retain` overlays a prior partial assignment without
  losing its surviving bits; `Holds.cascade` shifts them through both notes
  to constrain a third. No assumption of a fully blank input is made.
* `Atlas.Bounds.barrier` uses two descent clocks. Positive single ranks drop
  along every compatible successor, forcing sufficiently early rows into
  the zero-rank core. Inside that core positive pair ranks must decrease
  along compatible triples with the carried constraints above. Bounds r,t
  rule out r+t+3 intervals; the last supplies an endpoint-lag witness.

The final implication `Condensed.excludes` assumes both `D.Full 12` and
`D.Bounds 12 9 3`. They would exclude 66 exact 25-tick gaps, i.e. 67 marks
with the last at offset 1650. `Condensed.minimum27` additionally assumes
a valid ink enclosure, an eventual untagged record period q and q≥25.
**This packet alone proves neither that a suitable atlas exists nor a
new unconditional numerical lower bound.** No realization of 27 is asserted.
