# Effective finite candidates for each fixed diagonal strip span

Lean 4.36.0, no Mathlib. This builds on the strip periodicity theorem in `artifact/dot-2026-12-12-strip` (release commit `1c76cd19dc890a5561de9688845f672e36751765`). The proofs require **eventual confinement at the given span**; they do not prove universal strip capture or classify the surviving words.

- `DiagonalCutDriftBound` picks two identical signatures among the first D+1 fresh cuts rather than at unbounded positions. With D possible signatures the resulting translation magnitude is at most D.
- `DiagonalColumnPeriodBound` turns a uniform per-column visit limit C into a period cap P ≤ |m| C. Each phase is sampled in one of a common block of |m| distant columns. Its time residue identifies the phase, so the count is injective.
- `DiagonalTwoWallVisits` uses the nearer of the two walls in the depth bound. Integrating over a column gives C(W); using complementary parities for entry endpoints gives the smaller entry count K(W). These visit and crossing bounds do not assume finite support.
- `DiagonalStripFiniteCandidates` takes D(W) = 1 + (W+1) + ... + (W+1)^K(W). It proves a finite-support tail of span W has a translating period P ≤ D(W) C(W) with magnitude |m| ≤ D(W). `eventual_strip_finite_word` proves that the cyclic read word occurs in a finite list filtered by the existing consistency checker. The list is a necessary-candidate over-approximation; it does not assert every entry is a tail of span W. This is effective in principle, not a tractable exhaustive search at width 10.

At span 10 the Lean-checked constants are C=6813 and K=2178. `span_ten_period_explicit` gives the symbolic period limit `6813 * (1 + 11 + ... + 11^2178)`. The definition `signatureCount` computes the count by a scalar recurrence without enumerating words. No large certificate or default target has been added.

Run `bash artifact/dot-2026-12-12-effective/check.sh` from a checkout of this release with Lean 4.36.0 on PATH. The included axiom logs are not proof assumptions.
