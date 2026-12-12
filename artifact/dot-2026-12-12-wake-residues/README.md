# Exact wake colors and finite replay on infinite boards

- `settled_color_of_phases` identifies each sufficiently forward
  cell of the settled wake, not just the total mass. The cell is black
  exactly when an odd number of phases of a single physical period
  visit its full displacement class. The executable class test uses
  an integer division in any advancing linear coordinate, and checks
  both components of the resulting displacement. Phases are matched
  bijectively to visits of the cell.
- `finite_trace_iff_finite_replay` characterizes arbitrary boards that
  admit an exact finite-seed replay: only finitely many initially
  black cells are ever queried. In this case a finite seed reproduces
  every position, heading and read from time zero, not only a tail.
  It may discard infinitely many unqueried black cells.
- `nonstandard_short_needs_new_black` uses the below-126 classifier.
  Any translating behavior of positive period below 126 that is not
  standard period 104 must keep making first visits to initially
  black cells arbitrarily late and outside every fixed finite set.
  Arbitrary background ink behind an escaping trajectory is therefore
  no counterexample when the initial forward support is finite.

These theorems distinguish an already translating ant from the open
question of whether every finite orbit eventually translates.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and the
compiled `WakeTransport`, `FirstContact`, and `Period126Verified`
modules and their dependencies.
