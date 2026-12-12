# Sweep order and arbitrary-width local port budgets

An east launch into a diagonal half-strip followed by a west return
strictly increases its restricted board in a signed lexicographic order:
higher transverse levels are considered first, and ties are broken by
horizontal coordinate. The order is transitive and unaffected by
exterior rewrites. Thus an arbitrary sequence of west renewals cannot
cycle the same restricted board.

A two-species local directional count bounds arrivals and departures
separately. Summing the two-sided fresh-cut bounds gives for the aligned
span-ten cut 135 east entries and for aligned span twelve 408. These
use local whiteness and confinement, with no periodicity premise.
The sharper specialized span-ten quota in the fresh package remains
available; the point here is a uniform mechanism for wider strips.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-renewal-sweep/check.sh`.
