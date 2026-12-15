# Detecting and locating an eventual standard signal despite finite discrepancies

Lean 4.36.0, no Mathlib. Compile after `RibbonWarmed` and its imports.
Run `./check.sh "$LEAN_PATH"` with an absolute dependency path. The script
strictly rebuilds in a clean directory and compares every axiom report.

Namespace `LangtonsAnt.FinitePassage.Span.Ribbon`. These are comparisons of
**actual historical-enclosure records** with a proposed periodic reference.
The initial rectangle must enclose all initial ink; the running head is included
automatically. This is not a theorem about observation hardware or an adversary
who may alter the recorded bits.

* `Link.parity`: successive records on one axis must be separated by 2 mod 4
  when the old span is sufficient. `WideAt.check` applies the test to all
  same-parity gaps ≤104 when both spans are already ≥52.
* In a 611-bit comparison starting at relative phase 14, the central 464 bits
  start at offset 90. Deleting a central mark would leave a 104-tick gap;
  adding one would split a 2-mod-4 gap into two such gaps. Both are impossible
  if the two strict flanking records are present and intermediate same-parity
  ticks agree. Thus `Separated.restore` handles **any** pattern having no two
  same-parity discrepancies at distance ≤94. In particular `restore` recovers
  that central sample with up to one disagreement anywhere in the panel.
* With E disagreements over n ticks against **any fixed phase**, put
  `budget E = min (312 E + 3018) (520 E + 2441)`. If `budget E ≤ n`,
  `protect_prefix` locates a clean phase-aligned 464-bit sample, with its
  actual span and time guard, inside the first `budget E` ticks.
  These extraction theorems are independent of the numerical route proof.

**Conditional on Routes:** `budget_tail` gives a location r with
`r+464 ≤ budget E`, exact agreement from r on, and a diagonal standard tail
from offset r+426. `budget_stable` freezes the exact disagreement count from
that threshold minus 464; `budget_phase` aligns any two successful phases,
even on disjoint intervals. `budget_phase_iff` and `budget_iff` give the fixed
phase and arbitrary phase converses. On every nonstandard orbit `two_rates`
bounds every interval by `n ≤ min (312 E + 3017) (520 E + 2440)`, without a
separate width or initial-time hypothesis. No optimality is claimed. This
packet does not itself prove Routes or exhaust a numerical search.
