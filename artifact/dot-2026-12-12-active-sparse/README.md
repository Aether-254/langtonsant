# At least two eventually active marks without translation

Work in `LangtonsAnt.Bilateral.Active.Sparse`. Start from an arbitrary
board s; even the unqueried part may be infinite. At time n a mark is
a square black then and queried at some time ≥ n, including n itself.
Count times with at most one such mark.

* `late_pair`: if no suffix translates with positive period and
  nonzero displacement, every sufficiently late snapshot has at
  least two **distinct** active marks. Which marks may change.
* `limit`: in that case there are at most **13,952** exceptional
  times in the entire orbit. Equivalently, `trigger` forces physical
  translation from the existence of a sample of 13,953 distinct
  exceptional times. These are counts, not a time cutoff; there is
  no claim of optimality.
* `room` can use any list covering the blank positions at times
  0 ≤ j < 13,952. It bounds the number of sampled low-stock times
  with no translation **yet at the sampled times**, under the
  weaker hypothesis that the source is not eventually standard.

## Proof

Erase all unused initial marks of a snapshot, recenter on the head,
and rotate the heading north. The empty case gives the standard
blank run. In a nonstandard orbit the singleton must therefore be
queried at a point of the blank path. If its first index is at least
13,952, the archived **late-only** theorem `singleBlack_late_all`
already guarantees standardness, again impossible.

For `cap_one`, a cofinal sample under nontranslation would have
normalized active bitmaps converging to the empty core by the strict
drop in `ActiveCompact`. This cannot agree on the finite early blank
footprint while still containing a marker there. For the explicit
count, two equal marker positions in the normalized frame give the
same whole read suffix, hence physical translation from the earlier
sample. No early singleton cases are certified or assumed here.
In particular the result does **not** assert translation is standard.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveCompact`, release `Phase49Blank` and their dependencies. Both
local modules are rebuilt and all 12 theorem axiom reports compared exactly.

The initial audit used the resource-bounded `active-phase` overlay
for the `Phase49Blank` prerequisite. Its local import graph uses six
modules with alternate proof bodies (MaturePhaseRecovery, FreshPhaseRecovery,
HardPhaseRecovery, TrailRetrace, Phase49K2_1, Phase49K2) with original
theorem headers, plus 43 helpers. All 49 overlay sources matched fresh
generation. This is not a raw-byte build of those six release files.
The unsplit release API suffices; no early-cell replay is needed.
Use the `active-phase` packet (ordered source manifest SHA-256
`d3409d9bfb1a559ab49a8628bc378b9a545d34537c929f18fbe3d93665d627cf`)
to regenerate and replay this exact prerequisite.
