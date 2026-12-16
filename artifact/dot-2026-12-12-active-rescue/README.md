# A uniform description of late singleton recovery tapes

In `LangtonsAnt.Bilateral.Active.Rescue`, let t≥13,952 be the
first blank-orbit query of p, and put the only black site at p.
`pattern` describes the actual read tape starting **at t**:

* For any mature first-contact phase other than 49, the phase's
  recovery certificate gives a standard 104-step tail by delay
  33,148. This keeps the delay from each of the 21 previously
  checked certificates rather than just their eventual conclusions.
* At phase 49, use the archived alignment
  R = 52,421 + 104·(14+k) where t = 12,080 + 104·(13+k) + 49.
  The read tape on [52,421,R) agrees with the actual return
  reference, hence is 104-periodic whenever both indices lie
  inside. The whole tail from R+8,603 is 104-periodic again.

The 8,603-step recovery strip is not counted as part of the earlier
periodic fragment. No periodicity is asserted across either splice.
`Pattern.copy` transports the statement under equality of complete
future tapes. No new numerical recovery run is used: the proof reuses
the existing late singleton and phase-49 proof closure.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveMirror` and its dependencies. Both modules are rebuilt and
all 9 theorem axiom reports compared exactly.
