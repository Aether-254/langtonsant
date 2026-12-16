# Reusing the blank coordinate cover: 2,223 pre-onset hits

Work in `LangtonsAnt.Bilateral.Active.Atlas`. Low means at most one
currently black site queried at some nonnegative lag; a black head
counts. Pre-onset means no positive-period nonzero-drift translation
already holds on the entire suffix. No support hypothesis is used.

* `total`: at most **2,223** pre-onset low times in the whole orbit.
* `finite`: at most 2,223 low times on a nontranslating or eventually
  standard orbit.
* `detected`, `criterion`, `recurs`: more than 2,223 distinct low times
  iff a low translating phase occurs iff low times recur cofinally.
  A sample exceeding the bound contains such a translating phase.
  This would require a nonstandard singleton translator.
* `nonstandard`: at most **2,214** pre-onset low times on a
  nonstandard orbit. `absent` applies this to all low times for
  nontranslating sources. Hence 2,215 low times suffice for an
  eventual translation, not necessarily at a low phase.
* `discard` sharpens the nonstandard bound to 2,215−m given standard
  recovery at each of the first m archived coordinates. No such
  general recovery premise is assumed in the preceding results.

These are upper bounds, not exact counts, optimality or time bounds.
No decision procedure for future use of black sites is assumed.

## Counting

The archived blank cover contains every position queried at indices
0 through 13,951. Lean checks the list length 2,215; counting even
duplicated labels would suffice. Add one empty label and the seven
late samples of ActiveTotal, for 2,223. On a nonstandard source,
the empty label and all late samples are impossible. The first
coordinate is the origin: its sole mark is erased by the first
step, so that case also recovers. Discarding it leaves 2,214.
No classification of the other 2,214 cells is needed.

## Reproduction

Lean 4.36.0. Prerequisites: compiled `ActiveTotal`, its dependencies
including the active-phase `SingleBlackCover`, and the archived
`CoverPreflight` module shipped here. All three archived theorems are
the original cover proofs in namespace `LangtonsAnt.SingleSandbox`;
the input contains only coordinate-list definitions taken from the
release groups, **not** the proofs or imports certifying those
singleton starts. `python3 cover-verify.py RELEASE_SOURCE_ROOT`
checks the pinned release bytes and reproduces `CoverPreflight.lean`
byte for byte. Its separate offline coordinate check finds 2,215
distinct entries and exactly one origin. Those observations about
the explicit data are not additional premises of the Lean proof.

The archived kernel computation was already checked previously and
its object was reused. No duplicate full cover computation was run
for this extension. `bash prepare.sh RELEASE_SOURCE_ROOT OUTPUT_DIR "$LEAN_PATH"`
is the optional from-source recipe when that object is not present;
its single archived kernel scan may require several GiB. Then include
OUTPUT_DIR in LEAN_PATH. `bash check.sh "$LEAN_PATH"` rebuilds the
two new modules and compares all 15 theorem axiom reports exactly.
