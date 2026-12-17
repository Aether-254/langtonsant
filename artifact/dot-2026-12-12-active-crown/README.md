# A finite standard seed and saturation of the active-count rate

In `LangtonsAnt.Bilateral.Active.Crown`, active means currently
black and queried at some nonnegative lag, including zero.
For any source with a canonical read stream of phase i in Fuse's
convention, `cost` identifies the active cap predicate exactly
with the length of the corresponding minimum mask. Lower bounds
use deletion of all unqueried ink before the minimum-mask lemma:
this is why the result counts active sites, not arbitrary black
sites. The reverse implication transfers a whole read tape.

`seed` is the **single** finite source `Pigment.Fuse.bare 12`,
with immediate period 104 and drift (2,−2). Its phase at lag j is
(12+j) mod 104 in Fuse notation. Among lags 0,…,103:

* exactly 0 and 71 meet cap 11;
* all except 27 meet cap 21;
* every lag meets cap 22, and `full` also states this for all
  future lags without a first-period restriction.

No new numerical trajectory or mask search is performed. The
inputs are the already checked Fuse phase profile and bare stream.
The caps concern the active set at each snapshot, not the total
black support accumulated along the highway.

Consequently the universal optimal rate at cap 11+n is at least
min(104,2+2n)/104 via the sample-growth argument, and at cap 21
it is at least 103/104 via the sharper phase profile. At cap 22
and every larger cap the optimal rate is exactly 1, for both
the uniform long-window and additive formulations. This does not
exclude earlier saturation by a different translator. At every
cap at least 11 there is a positive rate with a uniform affine
endpoint. No exact intermediate rate is claimed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveGrowth` and its dependencies (including `FuseExtremal`).
Both modules are rebuilt and all 22 theorem axiom reports compared exactly.
