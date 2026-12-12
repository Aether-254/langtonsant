# Computable cyclic front filter for translating words

A positive southeast period with drift (m,-m) has exactly m strict
east-record phases and m strict south-record phases, counting cyclic
wraparound. The count is purely geometric and does not assume consistency
or a primitive period. Separately, the checked first-entry port theorem
restricts the heights of those cyclic record phases for consistent
width-ten words, via their finite-support realizations.

The certified standard 104-phase example has east record phases [31,41],
south [88,102], and their relative heights are [8,10,1,1].
The filter is a necessary condition and does not certify uniqueness.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-cyclic-front/check.sh`.
