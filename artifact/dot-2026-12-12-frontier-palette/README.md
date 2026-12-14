# Black singleton markers on both sides of a fresh frontier

Import `FrontierPalette`, namespace `LangtonsAnt.Palette`. This is a
necessary condition for nonstandard trajectories, using the already
proved eighteen-column detector. There is no `Control` hypothesis,
no new numerical certificate, and no claim of eventual highway.

`road` gives visits separated by at least 14 in height x+y in any
qualifying fresh eastward passage. It assumes an initially white
half-plane in front of the starting head and no standard tail; it
does not require the trajectory to fit in a strip. The separation
also pays for the combined horizontal overshoot beyond the two
tested sections.

In a strip of span 14+d, `pair` uses that separation to locate a
black cell in each of the two prescribed sections at a later
observation. Each chosen cell was visited exactly once. In this
two-marker statement the later head must lie outside the expanded
section; it may have retreated to the west. For span 16 the sections
are 20 columns wide. The four possible height pairs become three
when the arrival parity is aligned (`types16`, `aligned16`),
forcing at least one marker on an exact outer rim.

`record_cost` counts distinct singletons after any later retreat,
without requiring the endpoint head to be outside the sections.
`highwater16` handles a finite-support nonstandard orbit eventually
confined to span 16. A list of length m covering the specified
singletons on the outer six levels, at the later observation,
bounds the earlier eastward position strictly by
`X+17+20·floor((m+1)/2)` for every sufficiently fresh baseline X.
It assumes neither monotone advance nor any lower bound on speed.

With Lean 4.36.0 and absolute paths to precompiled `TraceHull`,
`GapDetector`, and their dependencies, run `bash check.sh "$LEAN_PATH"`.
The six modules and seventeen public axiom reports are rebuilt and
checked in a fresh directory.
