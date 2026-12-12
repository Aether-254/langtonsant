# Periodicity of the background actually read by a translating ant

Even with an arbitrary infinite initial board, the set of cells queried
by a translating ant is spatially periodic far forward, with period
its displacement vector. On that set both the **initial** colors and
the **settled** colors repeat. No condition is imposed on untouched
cells. The proof maps first visits by one time period after clearing
the initial prefix; the reads then force the two original colors to
agree.

Reflection plus complementation preserves the ant dynamics. Thus a
board with only finitely many queried **initially white** cells has
only the color-dual standard behavior if it has a positive period
below 126. This includes boards with finitely many white holes. Together
with the original finite-replay theorem, a positive period below 126
other than 104 needs genuinely new first reads of **both** initial
colors arbitrarily late and outside any specified finite set.

No new claim is made about trajectories without a translating tail.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `WakeTransport`, `InitialInkPeriod`, `TiltView` and their dependencies.
