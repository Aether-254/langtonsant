# Short three-cell diagonal period and width roster

For an initially finite-support translating tail whose drift
has coordinate magnitudes three, a period at most 146 must be
138, 142, or 146. In the corresponding transverse coordinate,
a containing strip has one of the following even widths:

* period 138: width 14 or 16;
* period 142 or 146: width 14, 16, or 18.

These are necessary alternatives and not existence claims. The
lower width follows by applying the full span-13 classification
and then excluding the standard highway using its period divisibility.
The upper width follows from the Crest period-width inequality.

With Lean 4.36.0 and the precompiled transitive dependencies of
`VaultCrest`, `CertifiedWidthTwelve` and `DawnBridge` visible, run
`bash check.sh "$LEAN_PATH"`. Import `CrestRoster`.
