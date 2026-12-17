# Minimum-active returns and a forced contact

At the minimum translating cap J, a low time means at most J
active marks: currently black sites queried now or later. A
pair A is two consecutive low times. A skip B is a low time,
a non-low successor and a low at lag two.

In `LangtonsAnt.Bilateral.Active.Turns`, assume an immediate
translating orbit with positive period, not necessarily least.
A reads white, white, black, with the next low **forced** at
lag three (`restart`), including a pair at zero. The first
white cell of A is never queried again (`final`). B reads
white, black. Its last low is the start of the next block.

`blocked` excludes AAABAA: pairs at offsets 0,3,6,11,14 and an
isolated low at 9. The skip's return at 11 is already supplied
by the next pair. The pose maps alone force a return to the
first departure site at offset 16, contradicting finality.

The one-step descent and two-step recovery lemmas require
neither a period nor finite support. The pattern exclusions
use the minimal translating cap, **not** any chosen cap.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSpiral` and its dependencies. Both modules are rebuilt
and all 14 theorem axiom reports compared exactly.
