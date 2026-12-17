# Exact patch recovery and fixed-cap obstruction under Stable 104

Import `SignTraceCap`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Capped`.
Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled absolute
paths for `SignTraceRigid`, `SignGrid104` and their dependencies. Verify
`sha256sum -c SHA256SUMS.txt`. The entry point collects the axiom audit
inline so the larger existing period classifier is linked just once.

## Equivalences on arbitrary source boards

For an orbit s, `Stable s 104` means each *fixed* reset Hamming horizon
eventually agrees with its 104-shift. A different cutoff is allowed
for every horizon. The following are equivalent:

* s eventually follows the standard highway.
* Stable 104, and some fixed k bounds the active ink count at arbitrarily
  late cuts (`capped_criterion`). Equivalently one may take k=23
  (`capped_23`), using the literal seed as a cover, not a claimed sharp bound.
* Stable 104, and some actual read limit has finite active ink
  (`supplied_criterion`). The rest of that limit's board need not be finite.

Active ink is black **at the cut** and queried then or subsequently. It
is not the entire black set. Limit positions and headings need not agree
with the corresponding source poses. Thus for any nonstandard s satisfying
Stable 104, every fixed active cap fails at every sufficiently late cut
(`growth`), and every read limit has infinite active supply (`infinite`).
These are conditional statements; the existence of such a nonstandard
source is not asserted.

## Why no active mass can escape along a selected patch

A cofinal cap supplies a genuine Compact.Patch c. Its finite core is an
actual read limit. Stable 104 gives this core the full 104-periodic reset
metric from zero, hence some eventual physical 104-translation.
Only that finite core needs `Classified.period`, the published
classification with the width obligation already discharged.

Choose a standard start U of the core. Beyond the source square cutoff,
the selected cuts n approximate the core through U+208 reads. This
places the phase-zero 208-turn seed marker at **n+U**, not necessarily n.
The rolling square clock makes that marker permanent. Including the
prelude of length U gives the core's whole normalized path from cut n.
This works for every sufficiently late selected n. The preexisting
marked sites are all used; conversely the recovered path prevents any
additional active black sites. Thus `realize` gives exact stock and
zero extras, and every core mark is queried. Unused colors are free.
The transfer itself (`recover`, `exact_stock`) needs only a standard
core and the period law for gap 4, not the full Stable hypothesis.

For a finite-active read limit not supplied by a patch, deleting unused
ink yields a finite state with that same read tape; the classification
is again applied only to the finite state. These implications do not
classify arbitrary infinite-supply limits or prove Stable 104 alone.
