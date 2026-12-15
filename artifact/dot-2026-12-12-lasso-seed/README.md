# Synthesize the initial black list of a prescribed infinite tape

Import `LassoSeed`, namespace `LangtonsAnt.Oblique.Clock.Lasso`.
Supply two lists of read colors u and w, prescribing u followed by
infinite repetitions of w. The empty w is invalid.

* `synthesize u w` returns either `none` or a concrete `FiniteState`.
  `none_iff` proves exact rejection: no finite initial coloring in
  any pose can realize the specified stream (or w was empty).
* `produces` proves that every returned state starts at (0,0), faces
  north, has a duplicate-free black list inside the square of radius
  floor((|u|+|w|)/2), and generates the **whole infinite** word.
* `Source.marks` describes the support precisely. In any realization
  in this frame of a finitely realizable stream, the returned marks
  are exactly the initially black cells ever queried. All other
  sites are left white. This is not a claim that every realizing
  initial board is identical.

## Construction

Each transient query contributes just one point. Each phase of w
contributes a ray with the observed displacement. The kernel proves
that integer division recovers the only possible hit index for one
phase and one point (`slot_iff`, `Source.visits`). The earliest hit
prescribes the initial color; unvisited cells can be white.

The geometric hull theorem restricts this scan to the observed
square of the first |u|+|w| query positions. For a candidate, `verify`
replays the supplied bits and checks the translated footprint using
the independently proved `Footprint.check`. There is no enumeration
of full boards or need to unfold a long periodic forecast.
`verify_eq` proves agreement with the separate bounded-prefix
algorithm in `LassoReview` for **every** input.

This is synthesis for a supplied stream, not a test for unrestricted
eventual periodicity of a given board. Run `bash check.sh` to check
the manifest, replay the Lean 4.36.0 sources and compare the audit
and smoke outputs.
