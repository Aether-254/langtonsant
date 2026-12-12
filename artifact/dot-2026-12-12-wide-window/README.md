# Parameterized, finite diagonal window detector

`WideWindow.fast s W M k N` simulates the finite board once for `N`
steps. Across four orientations it tests a fresh rectangle of transverse
span `W` ending at the current head, with west lookback `M` and advance
`k`. Instead of trying every possible transverse offset, it computes
the observed minimum and maximum in each rectangle. The geometry scan is
linear in trace length, independent of the requested span.

The checker is equivalent to the exact geometry predicate, and every
standard tail eventually accepts permanently for every span at least 10.
That alone does not prove acceptance implies standard behavior.

For an `AlignedSound K` span-12 crossing theorem, `WideWindowBridge`
proves soundness and completeness at span 12 with advance `K` (when
`K ≥ 12`), or span 13 with advance `K+1`. The
extra observation step and west column remove the vertical rim without
assuming the whole prefix, or any future orbit, stays in the strip.
The packet supplies the conditional reduction, not an `AlignedSound`
certificate.

Run `bash check.sh <LEAN_PATH>` after building the certified short-window
dependencies of the earlier width-ten packet.
