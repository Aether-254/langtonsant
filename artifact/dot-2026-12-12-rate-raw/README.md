# A terminal B crossing without a follow-up pair

Import `RibbonRawPlan` (ordinary Lean 4.36.0). Recheck with
`./check.sh "$SEARCH_PATH"`, where the absolute Lean search path
contains RibbonHundred and its transitive dependencies. It rebuilds the
eleven modules here in a fresh directory and compares every axiom log.

## Scope

The physical entry point is
`LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.physical`.
The two finite `Plans` are explicit hypotheses; no numerical roster
or assertion that those hypotheses hold is supplied in this packet.

Let t≥4, choose any initial ink rectangle, and suppose each of the
historical x and y spans at t is at least 37 (coordinate differences).
Record ticks refer to **departures**. Set i=0 at departure t; require
standard rotated marks i mod 104 in {0,14,47,57}, exactly on:

* the even offsets 0 through 416;
* the odd offsets 47 through 415.

Also require **no** records at offsets 426 and 451. This is a sufficient
trigger, not a claim of optimality. The final queried departure is
t+451 (452 ticks, arrivals through t+452). Conditional on Plans, the
position and pose translate every 104 steps from t+417, and the
standard read phase starts at t+426. No event at 463 is assumed.

## Why the terminal test is different

The first seven advances are the same checked deck interface as in
the longer panel. The last B crossing starts at arrival t+360.
There is no requirement of a future A pair. The standalone
`Paint.Raw.Flight` uses the terminal parity, **not** a terminal
upper depth bound. The scan and its two corner jumps are unchanged.
`Raw.project` passes the depth and six transposed columns directly
to the sink, without `filterOut`.

A successful `Raw.candidate` produces the usual standard portal or
one of two forced path witnesses. The latter prove an outward
**record** on arrival 10 or 35 moves after t+417, with all earlier
prefixes checked against the relevant historical front. Equivalently
their departure ticks are exactly t+426 and t+451. The two dark tests
therefore suffice. These witnesses are not an exhaustive
classification of arbitrary boards.
