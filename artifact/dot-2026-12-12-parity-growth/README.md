# One less observed bit for finite-support translation

Import `PulseGrowth`, namespace `LangtonsAnt.Oblique.Clock.Pulse.Lock`.
If two states translate from time T at positive periods P and Q,
and the **first** initial board has finite support, their entire
read tapes agree whenever their first n reads agree and

    T + P + Q ≤ n + 4.

For a common period cap K, `bounded` uses the sufficient threshold

    guard T K = T + max(W−1, 2W−6),   W = 2⌊K/2⌋,

with zero for K≤3. The equal-period case takes just W−1 tail
observations by heading parity. No coprimality, common pose or
equality of drifts is required. The finite-support bound is **not**
claimed sharp. It does not conflict with the sharp unrestricted
counterexamples, which use infinite support on both sides.

## Unit-gap proof

Let P=2p, Q=2q. Count black reads at even and odd tail offsets
in one block of each word, getting (e,o) and (f,g). Applying
the stripe sum of `PulseOverlap` separately to both columns
shows q e−p f and q o−p g have absolute value ≤1. The sum is
even by heading parity. The existing positive-growth theorem for
finite initial boards gives e+o<p.

If the first discrepancy were nonzero it would be ±1, furnishing
a Bézout identity directly. If the signs oppose then p divides
e+o; if they agree then p divides e−o. The former forces both
counts zero; the latter forces equality of the two counts in
each word, making p and q even. Neither admits a unit gap.
Thus the first discrepancy vanishes, certifying the next bit,
and the previous parity overlap theorem finishes.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay,
and axiom audit.
