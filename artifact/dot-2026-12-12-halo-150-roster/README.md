# The positive-period roster below 150

Import `Halo150`. Finite-support physical translation with positive
period P<150 either is the standard 104-step highway or has a
two-cell diagonal drift with P in {136,140,144,148}. This leaves
four candidates: it does not establish their existence or rule them out.

The old roster below 148 handles the smaller cases. At the next
possible even period 148, the new axial lower bound 156 excludes axial
translations. The 42-clock and period congruences then force the two
absolute components to be exactly 2. The final three theorems show
how strict span certificates (width at most 13 in the canonical frame)
for those four periods would finish the classification of physical
periods, eventual read periods, and consistent words below 150.

Run `bash check.sh <absolute-precompiled-LEAN_PATH>` with Lean 4.36.0.
The path must include `HaloComplete` and `AxialPeriod156` and their
dependencies; no numerical proof is asserted in this packet.
