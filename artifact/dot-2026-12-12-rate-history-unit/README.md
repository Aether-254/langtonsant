# Prices per target period, without changing the input length unit

Import `NoisyDenominator` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy`).
Replay with `bash check.sh PATH` supplying **NoisyJoint**,
**NoisyAttain** and dependencies. `NoisyOriginal` needs only
**NoisyJoint** and its dependencies.

Fix a baseline z, weights, and arbitrary target. Both Budget and
Outer obey the following for every positive P:

    feasible at q departures with coefficient r
    iff feasible at qP departures with coefficient Pr.

The coefficients are per block, the allowed slack is additive and
independent of the tested length. Restricting to multiples is easy.
Conversely, round k up to P·l with k≤P·l≤k+P, retain the same start
and observer, and trim the tested prefix. The price is nondecreasing
with length and the extra cost is at most Pr, absorbed by the slack.
No periodicity is required for this step.

For a q-periodic target, q>0, and physical period P>0 with drift v,
`original` and `original_best` give both exact thresholds in the
target's own unit: r works iff the optimal Pq-block quote is ≤ Pr.
The quote uses displacement qv and Hamming on the Pq-block.
In particular on any standard highway `standard_original` says
r works iff the universal 313-candidate optimum is ≤ 104r. Neither
period need be primitive. All comparisons are integral; no concrete
target or trajectory is evaluated.
