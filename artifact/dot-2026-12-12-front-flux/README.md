# Exact flux ledger for a fresh record column

Starting at an eastward arrival in an initially white fresh column,
and stopping at the first arrival in the next column, each failed
advance contributes a directed vertical flow. The integrated flow equals
an exact signed moment of the residual colored cells. The total signed
charge is ±2, and the suffix sums are nonnegative exact crossing counts.
The proof also checks endpoint parity and the time cost of repeated
attempts. No restrictions are placed on colors elsewhere on the board.

These are finite-path invariants; they do not guarantee subsequent
eastward escape or positive velocity. See the module for the precise
definitions, signs, and endpoints of each statement.

Verify with Lean 4.36.0: `bash artifact/dot-2026-12-12-front-flux/check.sh`.
