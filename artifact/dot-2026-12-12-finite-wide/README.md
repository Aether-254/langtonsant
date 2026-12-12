# Finite certificates for span twelve and thirteen

The width-twelve replay roster can certify a finite observed crossing,
without imposing a band condition on the whole trajectory or on the future.
A bounded rank plus a checked reserve for the eastward cut movements
forces an embedded standard seed. The verifier checks every charge
on every possible replay edge.

* Span 12: look back five columns and observe an advance of 263 columns.
* Span 13: look back six columns and observe an advance of 264 columns.
  One extra column on each side lets the proof remove the vertical rim.
* The executable geometry detector is equivalent to standard behavior
  for some observation time, and every standard tail eventually always
  passes. No claim of universal detector acceptance is made.
* As a further obstruction, any hypothetical nonstandard span-14
  translating tail must touch both exact rims periodically. Every
  block of 271 horizontal residues meets each rim, including when the
  two visits are at distinct positions or times.

Run `bash check.sh <LEAN_PATH> <width-twelve-build-directory> <output-directory>`.
The width-twelve check must have completed. Precompiled dependencies
include WideWindowBridge, SpanTwelveInk, and DiagonalColumnPeriodBound.
The build reproduces all payment proofs and checks the public wrappers.
