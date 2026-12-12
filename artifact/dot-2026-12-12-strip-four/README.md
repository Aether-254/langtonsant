# Four columns: at most 21 crossings of each cut

On any finite trajectory segment contained in four consecutive
columns, the total number of vertical moves through any fixed
horizontal cut is at most **21**, counting both directions.
Initial colors and heading are unrestricted. A checked example on
a finite 4-by-10 board attains 21 crossings in 185 moves.

Consequently a 4-by-H rectangle contains at most **42H − 40**
consecutive positions for H ≥ 1. This rectangle upper bound is
not asserted to be sharp. If an ant eventually stays in four columns,
each horizontal cut stops being crossed after a finite time and
the ant escapes to one end. The latter theorem holds even on an
infinite board and does not give a lower bound on endpoint speed.

The proof compresses alternating axes to a row automaton. A shared
102-node finite trie covers excursion traces; the closure and
compatibility checks use no additional axioms. The optional generator
reproduces the literal trie; its output is not trusted by the kernel.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0,
with `StripMark` from the strip-occupancy packet already compiled.
