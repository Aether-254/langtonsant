# A tight wall pair fixes eleven consecutive reads

Entry: `import BasinDockReport`. Direct external dependency:
`BasinSpitReport`. Namespace `LangtonsAnt.Basin.Dock`.
This is a symbolic necessary condition, with no new tables.

## Exact hypotheses

Take a finite-support `HighwayFrom s T P v`, P>0, v.1=k>0.
Take q=false and signed rank x+y when v.2=−k, q=true and
rank x−y when v.2=k. Let L,H bound the first P ranks of
`run s T`, excluding the terminal phase. `physical` gives separate
rules for the two walls.

`Rule.pair` requires a **maximal** cyclic run of two selected
residues c,c+1 on the wall, interpreted modulo k. Their exterior
neighbors are absent from the complete wall list. Require their
own matching Strand bill to have at most five phases (hence
exactly five): rank L+2 with x−1 in this pair for the lower
wall, or H−2 with x+1 in it for the upper wall. This does not
count unrelated phases on the same rank. Alternatively,
`Rule.equality` derives the result for every cyclic start under
Spit's whole-wall equality 2Z=5A; this is vacuous on an empty wall.

## Forced order and word

There is an actual eleven-query segment at nonnegative offset n
from T. Its colors from n through n+10, inclusive, are

    black white white white white black white white white white black

The two exposed wall queries occur at offsets 2 and 8. In the
original coordinates they occupy exactly the neighboring columns
x and x+1 with x congruent to c modulo k. The forward order is:

| rank | lower wall | upper wall |
| --- | --- | --- |
| x+y | x then x+1 | x+1 then x |
| x−y | x+1 then x | x then x+1 |

The proof also gives the reduced start t=n mod P and exact
phase reads at (t+i) mod P for 0≤i≤10. It proves 16≤P using
the two selected columns and Delta's four-rank pressure, then
proves these eleven phases are distinct, including through any
period wrap. There is no inference of a nonempty realization.

## Mechanism

A true pair lifts to a physical line with both neighboring lows
absent on the entire recentered tail. Reducing a six-visit peak
witness modulo P would contradict the five-phase bill. The
entering peak has three visits and the other has two; the
latter's first arrival must be white. This forces a black
transfer at the shared junction. The other peak has only its
loop return available for that transfer, fixing the six-tick
separation. Both signed orientations are proved. At the upper
wall a quarter turn swaps the sign and translates the wall x
coordinate by −H; transporting back preserves the actual order.

## Replay

Use Lean 4.36.0 and `bash check.sh` with the published prerequisites,
or `bash check.sh --direct` with their checked modules on LEAN_PATH.
The seven modules are rebuilt in dependency order and the public
declarations are audited.
