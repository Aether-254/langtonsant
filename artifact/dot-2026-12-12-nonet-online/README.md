# Streaming nine-entry capture and a checked example

`seekNonet` is the exact streaming sparse-cut detector at reach 27
with at most nine entries. The soundness theorem returns one of two
standard diagonal directions, and the completeness theorem finds an
earliest observation whenever there is a valid in-budget witness.

For a north-facing ant at the origin with only (2,4) black, Lean checks
the exact geometry at time 1,775: x=32 and exactly nine eastward
entries through the fresh cut x=5. The new detector therefore certifies
standard behavior. The pure finite-board simulation is split into
small checked snapshots; its generator does not supply any axiom.

The accompanying executable smoke test also reports that the first
nine-entry acceptance is at 1,775, while the older eight-entry search
returns no observation within that budget, both in the east frame.
The smoke test is not used as a proof premise, and no general sharpness
of the reach 27 is claimed.

With Lean 4.36.0 and precompiled `CutSearch` and `NonetCapture`
dependencies, run `bash check.sh <absolute-LEAN_PATH>`.
