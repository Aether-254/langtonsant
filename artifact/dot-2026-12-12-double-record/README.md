# Minimum period 52 for finite-support translating tails

The checker analyzes fresh record windows for a drift of two columns.
The trajectory proof transports sufficient forward agreement by a period,
selects the shorter of the alternating first-hit gaps, and checks the
remaining cases with arbitrary backward colors. A period congruence and
the earlier speed bounds handle all other displacements and lengths.

The resulting kernel-checked bound P ≥ 52 applies to every translating
tail of a finite-support orbit, and to every consistent read word.
It is a lower bound, not uniqueness or convergence to the 104-step word.
The only update to the checked refined clock source is to export seven
existing helper lemmas; their proofs and statements are unchanged.

Verify with Lean 4.36.0: `bash artifact/dot-2026-12-12-double-record/check.sh`.
