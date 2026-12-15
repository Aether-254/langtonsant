# Exact charge criterion for the projected two-lane clock

`import TwinProjection`, namespace `LangtonsAnt.RankPorts.TwinWall.Word`.
For a positive-depth wall window write C for all inward crossings and
J for inward crossings of the last cut. Then `project_iff` says:

    w.Projectable ↔ 2(C+J)+4 ≤ w.horizon.ticks.

The horizon is a parameter, subject only to the existing
`WideHorizon` constraints. The physical period can be arbitrarily
large. For example a window with C=59 and J=10 projects at 148 even
though its 108 live phases exceed the former 76- or 82-phase smallness
tests. This is a budget example, not an existence assertion.

## Why no live-count condition is needed

* `VaultHalf`: select the retained phases whose layer has the same
  parity as the last retained layer. There are exactly C such phases.
  The single-step difference between this tally and the inward charge
  telescopes using max(0, floor((depth-height)/2)).
* `VaultPartner`: if each phase has an incident edge preserving a lift,
  every retained phase off that parity has such a neighbor still in the
  window and on the selected parity. The cut is not retained. At the
  cyclic wrap the +1 correction of the lift cancels its change over
  the period. Thus the number of distinct active lifted coordinates
  and hence every squeezed height are bounded by C, with no extra
  wrap term.
* `VaultVertical`: a turning path with heading closure has one
  horizontal and one vertical edge at each phase. One preserves the
  chosen lift coordinate. `Vault.Wall.ant_height` holds for any
  nonzero displacement, independently of board consistency.
* `TwinProjection`: `compressed_height` instantiates the generic
  result. The fit inequality and horizon cap already give C ≤ 72,
  enough for the existing packed matrix range. Thus
  `project_of_fit` and `project_iff` require no extra size test.

As in the original projection, this is a statement about the clock of
a selected window. It does not assert that a projected prefix is a
physical word at the smaller period.

## Replay

Build the existing dependencies listed by `check.sh` and run
`bash check.sh --direct` with their compiled modules on LEAN_PATH,
or run `bash path/to/check.sh .` from the repository. All four
proof modules are symbolic. The script verifies the file manifest,
compiles with warnings as errors and checks the ordinary axioms of
every exported theorem.
