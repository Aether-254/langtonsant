# Exact streaming search for sparse cuts

This search simulates a finite board once in the chosen rotation.
It maintains a hash-set board and one count per cut. It checks
the cut a chosen distance behind the head. The reach and the
allowed entry count are independent numeric parameters.

The Lean proofs certify the exact first observation in budget,
and show that a sparse-cut witness anywhere in the observed
prefix must be found. At parameters (18, 8), an accepting
observation proves a standard northeast or southeast tail
relative to the chosen rotation. Other parameter choices are
search criteria, not automatic claims of standardness.

In the executable southeast example, the search accepts at
step 1,001 with eight entries allowed, but does not accept by
that step with seven. This illustrates the orientation-disjunctive
theorem and does not contradict the directed seven-entry result.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `FreshCount`, `OctetCapture`, and `AxisCaptureSharp`.
