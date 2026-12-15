# A fixed 112-bit observer for a 464-tick sample

Entry: `import RibbonWatch`, namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Probe`.
With Lean 4.36.0, run `./check.sh "$paths"` where the absolute search
path includes `RibbonHamming` and its dependencies. The checker uses a
clean output directory and compares all axiom logs. No numerical route
certificate is needed to replay this packet.

At offset i, the bit reports whether the departure at t+i enlarged
the historical enclosure initialized by [a,b] × [c,d]. It does not
name the axis, direction, cell or turn. The target untagged word has
marks at 0, 14, 47 and 57 modulo 104. Times refer to departures.

* `grammar`: suppose the initial rectangle covers all black cells,
  t ≥ 4, and both historical spans (max minus min) at t are ≥ 47.
  For successive marks within each parity separately, consider gaps
  ≤ 94. Every such gap is ≥ 6 and 2 modulo 4. A gap ≤ 14 forces the
  next to be 10 or ≥ 30, and three consecutive gaps ≤ 14 are impossible.
  A six-tick case is retained. Five 26-step branch tests are checked
  directly by the kernel, with partial cell memories and the actual
  four-tick prehistory constraint for the excluded fourteen-tick trace.
* `count`, `Match.decode`, `recover`: testing 112 fixed untagged
  bits (19 required ones, 93 required zeroes) is equivalent to
  matching the full panel [t,t+464), under the above guard. The
  executable `watch` consumes just the bit oracle, not a state. Tests
  at other offsets are not needed. This implication does not use
  `Routes` or assume a translating trajectory.
* `physical`, `forever`, `iff_standard`: given `Routes`, a positive
  guarded test gives 104-step translation from t+417 and standard
  reads from t+426, and the record word agrees forever beginning at t.
  Conversely every eventually standard trajectory passes at arbitrarily
  late suitably aligned starts (`late`). This is not a time limit
  for testing negative instances or a claim that every orbit passes.
