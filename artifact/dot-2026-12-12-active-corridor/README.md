# The exact positive return lane for phase 49

Work in `LangtonsAnt.Bilateral.Active.Corridor`. Take an **arbitrary**
state u agreeing with the standard seed on x+y≤0, including the same
pose (`AgreesBelow 0 u highwaySeed.toState`). Coordinates are in this
fixed entrance frame. All statements below about the flipped orbit
use `flip49 u k`, the state obtained by toggling the current site at

    104·(k+13)+49

and time thereafter is counted from the toggle.

## One strip, no holes

For k ≥ 26 the old-side sites queried by the flipped **reference**
(seed) trajectory are exactly

    x+y > 0,     68 ≤ x−y ≤ 78.

`full` proves both directions. The 22 archived fresh phases inject
into the 11 seed diagonals times two longitudinal parities: a repeated
class would give the same site two different first visits. There are
thus no missing classes. The return formula for phase i in block j is

    (39−cyclePos(i).x, −37−cyclePos(i).y) + (2,2)·(j−k).

Positivity places every eligible site's block at j≥k−2. For the
pre-return prefix, the previously checked packing box gives x+y≤104
before the depth shift, hence x+y≤0 after it. This extracts an
existing guard; no trajectory search is redone. The sufficient
depth 26 is not claimed optimal.

## The equivalences

`Clean u` means precisely that every site of this **positive** strip
is white in u, with no restriction on the rest above the cut. At
every k ≥ 26 this is equivalent to each of:

* exactly the same entire future pose path as the flipped seed;
* the standard phase-zero highway from `trailDelay` = 52,421 with
  displacement (2,2);
* **some** physical displacement giving period 104 from that time.

Across all depths it is also equivalent to existence of a uniform
bound on **onset plus period** on a cofinal set of depths (`uniform`).
Here the bound, not the onset, period or displacement, is fixed.

## A hit obstructs early recovery, not all recovery

If the strip is not clean, the actual and reference read tapes first
differ at some t ≥ 52,421 + 104·(k−2). The reference reads white
there, the actual run black. If the actual orbit has a physically
translating suffix starting at b with positive period P, then

    52,421 + 104·(k−2) < max(52,421,b) + P + 104.

For P=104 one obtains the stronger b > 52,421 + 104·(k−3).
The proof needs actual **infinite** suffix periods of both tapes,
plus agreement strictly before t. If t were large enough, compare
the four corners t, t−P, t−104 and t−P−104 to contradict the first
different read. The failed clean test is **not** a proof that the
actual trajectory never becomes standard.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveMirror` and its dependencies. Both local modules are rebuilt
and all 23 theorem axiom reports compared exactly.
