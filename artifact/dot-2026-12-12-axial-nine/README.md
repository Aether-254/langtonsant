# Escape from every axial strip with nine rows or columns

Crossing an initially white rectangle twelve columns wide and nine
rows high forces a transverse exit while the ant is still in its
columns. No assumptions are made about the board outside that rectangle
or about time spent west before reentry.

In particular, a finite-support orbit cannot stay forever within nine
horizontal rows or nine vertical columns after any finite transient.
A horizontal translating period must contain visits to at least ten
different heights.

The proof checks all four launch ports for each of 275,057 reachable
west-return masks. A paired natural-number replay is proved equivalent
to the reference step-by-step semantics, so all decisions are made inside
the Lean kernel. Generated source data are not trusted and can be
reproduced from the deterministic Python witness generator.

Run `bash check.sh <writable-build-directory>` with Lean 4.36.0.
The generated proof has 35 data/lookup modules and 1,075 chunks;
the driver caches only products whose exact toolchain, dependency
and source/output hashes match. It requires a sizeable kernel build.
