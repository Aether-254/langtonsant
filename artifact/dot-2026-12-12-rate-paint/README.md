# Phase 95: exact small corner stencil and a checked strip transfer

Import `RibbonExact`; namespace
`LangtonsAnt.FinitePassage.Span.Ribbon.Paint`. Build with Lean 4.36.0
and `bash check.sh "$LEAN_PATH"`, using absolute search directories
for `RibbonEight` and all dependencies. No generated chart is needed
for this packet.

## Exact local test

Place the origin at the current head and rotate the current heading
to east. Suppose x≥0 and y>5 are each white. The test `CorrectDots`
specifies **23 distinct cells** within −4≤x≤−1, −1≤y≤5. These are
13 black and 10 white sites. Then `dots_iff` says this test passes
**if and only if the next 104 reads are standard starting at phase 95**.
It needs no finite-support, eventual-period or record-history premise.
The necessary direction `dots_needed` does not require the two white
half-planes. Use `#eval dots` to inspect the coordinates and colors.

In the chart notation, the above means a perpendicular positive
chart with the current heading d, u=1 and v=5, satisfying `Blank`.
The independent mask form `sealed_block` uses identical observations,
observing just the specified columns via `stencil`. This statement
concerns one block, not an unconditional pulse converse.

## Physical overapproximation

`transfer` proves the soundness of `launch` with `produce` for any one
of the two physical arcs, any collection of bit lanes and any terminal
predicate. A lane stores the incoming board on the first W columns
and H rows of the 32 by 32 chart square. The supplied reads constrain
each visible bit; unobserved cells can be arbitrary. The columns and
rows agree at their intersections. Paired change masks preserve both
views, and live lanes share a traversal until a read distinguishes them.

Once the forced prefix is over, a visit with u≥W and v≥H can omit the
entire hidden excursion up to first reentry. The two possible boundary
crossings are enumerated with the correct parity and separate horizontal
and vertical travel budgets. The new budget is an upper bound, not an
exact residual clock. A direct exit is also possible if H=0. The
reduction does not assume that every generated jump can actually occur.

The terminal guard uses only first-color requirements of the following
entry prefix. Surviving lanes project to widths W′≤H+2 and H′≤W at the
change of chart (u′,v′)=(v+2,u), with both new leading columns cleared.
A caller still has to prove coverage of its particular finite rosters;
this packet does **not** establish the eight-arc numerical closure.
