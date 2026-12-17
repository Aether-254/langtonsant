# A universal noisy optimizer for every standard highway

Import `NoisyAttain` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy`). Replay
with `bash check.sh PATH` supplying **NoisyJoint**, **CostCharge**
and dependencies.

On a standard highway, the optimizer is independent of the seed,
drift orientation, transient, and supplied historical thresholds.
For each of the 313 distinct streams u in the fixed `Wheel.atlas`,
score the joint block of L=104q departures by

    score(u) = a.pad * q * fee(u) + a.err * Hamming(w,u;L).

Here q is a positive **multiplier**. Any target w periodic with
period L is allowed; in particular a q-periodic target works, and
a 104-periodic target may use q=1. The two natural weights can
vanish. The fee per 104 departures is 0 on full rotations, 2 on
either parity projection, 4 on silence (see `Cost.fee_family` and
`Cost.silent_fee`). `winner` minimizes the score by a finite
comparison of that list; `optimum` returns its score.

* `standard_optimizer` and `standard_target`: this minimum is the
  sharp additive-constant rate per L departures for both Budget
  (arbitrary starts and observers) and Outer (one arbitrarily late
  start, enlargements only). For interpretation see NoisyJoint.
* `standard_witness`: the actual selected stream is realized on
  all kL windows at one arbitrarily late t by enlarging z, with
  exact raw gap kq·fee + gap(fronts(t),z) and exact Hamming cost
  k times the one-block Hamming distance.
* `standard_allowance`: a single H suffices even while q varies.
  For any observer, any t, and M with t+LM≥H, the price on kL
  departures plus (M+2) times the optimum is at least k times
  the optimum. `allowance` proves the general translating version.

No numerical instance is evaluated. The optimizer is conditional
on standardness, not a test that every trajectory is standard.
