# A 204-query trigger without time or span guards

Entry `import RibbonScreen`, namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Probe`.
Run `./check.sh "$paths"` using Lean 4.36.0 with absolute import paths
including `RibbonWatch` and its dependencies.

An initial rectangle containing all black cells is still required.
There is no lower bound on either historical span or the start time t.
The executable `screen` reads only untagged expansion bits. Its fixed
list `script` has length 204 and uses offsets 2 through 2857 within
the 2858-tick interval starting at t.

* The first 92 probes check **ones only**, at the four target marks of
  each of 23 blocks. Regardless of the other bits, time parity and
  monotonicity force both historical spans to be at least 47 when
  the 112-query panel starts at t+2394.
* `recover_screen` reconstructs that exact 464-tick panel. This step
  needs no numerical route certificate. It does not reconstruct
  unobserved zeros of the earlier lead-in.
* `standard` and `screen_iff_standard` are conditional on `Routes`.
  A hit gives matching records from t+2394, 104-step translation from
  t+2811 and standard reads from t+2820. Every eventual standard
  highway has such a hit.

This is a sufficient sample size, not a lower bound. The separate
112-query optimum concerns testing one exact panel on a class of
abstract bit words, not the present physical implication.
