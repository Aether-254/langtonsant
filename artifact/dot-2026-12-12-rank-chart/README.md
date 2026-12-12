# An asymmetric rank chart for the balanced period-132 checker

This packet checks a conditional shortcut for the lower-side search
of the two-lane balanced-clock reduction. A deeper top-side shape
chart contains signatures keyed by depth and even/odd cost. When
a bottom prefix leaves at most 27 crossing units, any compatible
top prefix must occur in this chart. The theorem deals with every
possible partner depth, not just the depth-seven split. In particular
it does not equate the total span to fourteen.

`wide_span_of_asym_checks` is a verified conditional
reduction (the Lean theorem is in namespace `LangtonsAnt.RankPorts`):
the existing two cheap checks and full top check, plus the deeper
chart and faster bottom checks, suffice for span ≤13 through P=132
for drift (2,−2). The concrete numerical kernel proofs are **not**
part of this packet. The literal chart is untrusted until replay.

`BulkGuarded` proves early diagonal contradiction rejection sound:
for any real clock model its result is exactly the old packed closure.
`ChartWork` provides small independently resumable proof targets.

Use Lean 4.36.0 and the compiled balanced-clock modules. Run
`bash check.sh <precompiled-LEAN_PATH>` for the soundness modules.
For generator replay, carry their compiled directory into LEAN_PATH,
make a scratch directory with a `probe` subdirectory, and run:

    lean --run /path/to/ChartDump.lean > probe/chart27-trace.txt
    python3 /path/to/make_chart.py probe/chart27-trace.txt DeepChart.lean
    lean --run /path/to/BottomDump.lean > probe/bottom27-trace.txt
    python3 /path/to/generate_deep.py

The dump and generator choose data and partitions only. They are not
used as proof premises.
