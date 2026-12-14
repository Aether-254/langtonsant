# Physical consequences of observing the standard pulse train

Import `RecordShape`; namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` in Lean 4.36.0 with an absolute
search path containing `RecordCanonical` and its dependencies.

`StandardSignal s a b c d` means that after some aligned tick U, the
**untagged** record bit of the historical enclosure is one exactly at
offsets 4, 37, 47, 94 modulo 104. It is weaker as a hypothesis than an
assumed physical turn or read word. In particular the alignment is
unique modulo 104, by the separation-33 marker.

* `signal_of_standard` proves this observation from a known standard
  highway, for any finite initial boundary values.
* `PulseFrom.tags` recovers the axis tags by time parity: the ordered
  horizontal phases are either [4,94] or [37,47], the other pair
  giving the vertical phases. Both axes grow by two per block.
* With the initial ink enclosed, `StandardSignal.physical` forces a
  translating tail of period 104m and drift (±2m,±2m), m>0.
* `StandardSignal.shape` shows that **every** positive physical period
  of such a trajectory has this form, even with a different start.
  `StandardSignal.short` gives period 104 and coordinate magnitudes
  two if such a period below 208 exists.

This is a necessary reduction. Observing the named pulse train alone
has not been proved here to imply the standard read word, or even
that m=1 is available.
