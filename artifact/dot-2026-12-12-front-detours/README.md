# Exact front gradients and two-column record detours

The signed cut histogram from the fresh-column flux theorem recovers
each terminal black cell by taking adjacent differences, with the
separate exit-cell contribution. A white exit requires a particular
additional residual color and at least four attempts.

If a fresh-to-next-record trajectory segment stays in the two columns
X−1 and X before its next record, its displacement in y is exactly one,
its length is 6 modulo 8, and the initial front column retains exactly
the specified two black cells. If the next column is also white, the
same shallow pattern cannot recur immediately. In the general crossing,
the exact travel cost splits into front attempts and additional west
moves. These are finite-path theorems, not an assertion that a path
crosses indefinitely or reaches a standard highway.

Verify using Lean 4.36.0: `bash artifact/dot-2026-12-12-front-detours/check.sh`.
