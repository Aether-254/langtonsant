# Axial periods are at least 164

Import `AxialPeriod164`. The two independently checked finite
wall-budget exclusions (bottom-six cap 17 and top-three cap 21),
the ordinary odd one-way period traffic, and the existing 42-clock
give **164 ≤ P** for every positive axial translating period from a
finite-support board. The same bound holds for consistent read words.

Consequently, **164 is the only remaining axial candidate below 168**.
It must drift two cells, and its canonical east word must occupy
ten or eleven transverse levels. This is a necessary restriction,
not an existence assertion. No nonaxial case is excluded here.

Run `bash check.sh <absolute-precompiled-LEAN_PATH>` using Lean 4.36.0.
The precompiled path must include `AxialCapPair` (axial-cap-pair),
`AxialRailBottomSeventeen` (axial-bottom-seventeen),
`AxialRailTopTwentyOne` (axial-top-twenty-one), and their dependencies.
