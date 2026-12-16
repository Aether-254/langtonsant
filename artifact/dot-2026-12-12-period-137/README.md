# Exact period 136 exclusion and the below-138 classification
`import Exact136Checked` with Lean 4.36.0 (no Mathlib).
For finite-support initial boards, a positive eventual physical translation
period less than 138 is exactly 104 and the trajectory is eventually standard.
The analogous positive eventual read-period statement and a separate
consistent-word result are exported as well. This does not show that an
arbitrary orbit translates, nor does it exclude any larger period.

The numerical result is `exact136_checked_span`: a period-136 consistent
word normalized to displacement (2,−2) has transverse x+y span at most 2.
This bound, the already published period-132 bound, and the certified
reduction yield the classification. The earlier width-16 packet alone
did not classify the remaining period-136 case.

## Replaying
Precompile the published `exact-136-width-16`, `period-135`,
`shared-chart-136`, and `shared-chart-checked` packages with their
transitive prerequisites. Use their absolute compiled module paths in
`bash check.sh "$PREREQUISITE_PATH"`. This packet reuses exact matching
upper-width group sources from the first package; `order.txt` lists the
missing modules in build order. Build is serial, memory guarded and
may be lengthy. The audit lists ordinary kernel axioms only.

The formerly expensive job 483 is split into disjoint original cursor
segments, including five singleton leaves under its first segment.
`L136J483Final` checks their exact join against the original cursor
statement. The rebuilt Batch144 imports that join together with its
three existing independent chunks.
