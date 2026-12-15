# A 21-step pause in every 50,216 ticks

Import `PulseVerified`; namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` with Python 3, Lean 4.36.0, and
absolute Lean search directories including `PassageEnclosed` and its
dependencies. The script regenerates six kernel-split proof files,
checks the source hashes, builds serially with warnings as errors,
and compares the axiom reports.

For a historical enclosure covering the initial ink, a start j is
quiet if all 21 moves stay inside the closed rectangle that had been
reached by the start, i.e. none adds a new row or column on *any* side.

* `quiet_twenty_one_count`: for any T and N, among N starts beginning
  at T the quiet count Q satisfies N ≤ 254 Q + 50,195.
* `quiet_twenty_one`: there is a quiet start T+j with 0≤j<50,196.
* `finite_enclosed_twenty_one`: any finite-support board admits an
  initial box such that this holds for every T; all 22 observed poses
  in the pause lie in that start's historical enclosure.

The analytic reduction charges overlapping windows. If a long run of
windows has exactly one record each then successive records must be 21
ticks apart. Once the spans are large enough, a fixed six-arrival
corner traversal is forced up to rotations (not reflections). The
small-span start-up loss is included in the additive constant.

The only generated checks address the six even lags 0,2,4,6,8,10
of this 105-step blank-corner traversal. Their branch links and leaves
are proved by kernel reduction, not trusted from Python. This is not
a simulation over a 50,216-step input and is not a claim that 21 or
the quantitative thresholds are optimal.
