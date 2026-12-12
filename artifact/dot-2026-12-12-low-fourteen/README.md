# A thirteen-mark excess above a standard comparison core

## Scope

For any finite seed, let c be a cofinal cluster with cap k. The new
kernel-checked statement is
`LangtonsAnt.LowBlack.Cluster.standard_thirteen`:

    EventuallyStandard (back c.core) → c.marks.length + 13 ≤ k.

It concerns the **reversed persistent core**, not the actual orbit.
No property of the forward comparison is assumed. A hypothetical
cluster capped at thirteen would therefore have exactly one persistent
mark and a nonstandard reverse comparison
(`Cluster.thirteen_obstruction`).

`eventual_fourteen_of_single s` gives the whole-board floor fourteen
for every seed s **given** the theorem that every singleton seed is
eventually standard. The default checker proves this implication and
type-checks its interface, not the release's entire singleton family.
This is not a fourteen-mark estimate outside an arbitrary finite set,
nor a proof of divergence or universal standard behavior.

## Replay

With Lean 4.36.0:

    bash artifact/dot-2026-12-12-low-fourteen/check.sh

The lightweight replay builds only five specified Lake roots, then
compiles the named siblings, all local modules, the statement-level
interface and the public-theorem axiom audit. No imported proof of the
singleton statement is required, and no singleton axiom is declared.

For an optional **full bridge** on a checkout that already has
`SingleBlackTheorem.olean`, use:

    LOW_FOURTEEN_RELEASE=1 bash artifact/dot-2026-12-12-low-fourteen/check.sh

The additional check imports `SingleBlackTheorem` and applies
`eventual_fourteen_of_single s singleBlackAt_standard`. It fails if
the prebuilt family is absent instead of initiating a large build.
This full bridge is separate from the lightweight audit.

## Argument

Normalize the reverse comparison at the start of its standard word.
By stabilization, the first additional mark in the actual reversed
snapshot is arbitrarily late, hence far southwest. The remote budget
is at most twelve under the contrary assumption. Every quadrant
contains an arbitrarily remote mark, but a northeast mark need not be
far in both coordinates.

To control the lower rows, first suppose there is a far northern mark.
The six-cell charges at both vertical ends force all far southern marks
into the bottom three rows. Otherwise the two upper quadrants supply
distant east and west witnesses. This forces each of those flanks into
its last three columns. Trace-hull domination lets us crop the highest
mark on each flank:

- At the east flank the 4×3 crop has a restored west column and an
  occupied top row. It costs at least two marks.
- At the west flank, after a quarter-turn, the 3×5 crop has two
  restored bottom rows and an occupied right column. It costs at
  least three marks.

The checker verifies 264+228 and 585+792 outside masks respectively,
using both invariant axis parities, every compatible entry, and up to
30 internal steps. These are inductive witnesses, not axioms. The
asymmetry matters because reflection alone changes the turn rule.

A further occupied remote row below those five marks but above the
last three would cost a stripe pair, for 5+6+2 > 12. Rotate for the
column argument. Thus the contact lies in a 3×3 corner with a clear
buffer even without opposite diagonal drift. The translated comparison
and the blank reference have identical flips there after alignment;
the earlier prefixes miss the crop by the displacement bound. The
kernel-checked corner obstruction from the thirteen-floor packet
then forces an impossible crossing of the trace hull.
