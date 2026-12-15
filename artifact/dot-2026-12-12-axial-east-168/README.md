# A normalized target for the next axial exclusion

With Lean 4.36.0, import `AxialEast168` after compiling `AxialFront168`
and `FourClock168` and their dependencies. Run `sha256sum -c
SHA256SUMS.txt` and `lean -j1 -M2050 -DwarningAsError=true AxialEast168.lean`
to reproduce the ordinary audit report.

Every positive axial period strictly below 172 on a finite
initial board is 168. Rotating the state at onset reduces the
orbit to eastward displacement (4,0) starting at time zero.
Its counts of east steps by the four cut residues must belong
to the earlier eight-profile list up to cyclic rotation.
This is a necessary reduction, not an existence or exclusion
result for period 168 itself.
