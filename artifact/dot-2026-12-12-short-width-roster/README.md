# Necessary diagonal widths for periods 132 and 136

In the canonical southeast frame with displacement (2,−2), a
consistent word of length 132 must have actual diagonal span
**14**. A consistent word of length 136 must have span **14 or 16**.
These statements do not assert that such words exist.

The established span-13 capture theorem rules out a smaller width:
realizing the word as a finite-support trajectory would force 104 to
divide its period. At length 132 the lower-nine Twin charge of at
least 37 forces any span ≥16 to meet the certified top-seven query.
At length 136 the period-free Twin wall bound eliminates width ≥18.

The two modules are `WideTwinBridge` and `WideTwinRoster`. Run
`bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and the precompiled Twin,
period-131, and upper-side wide-chart dependencies.
