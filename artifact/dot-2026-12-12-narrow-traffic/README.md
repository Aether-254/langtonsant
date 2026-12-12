# Saturated cut profiles in oblique rank span 32

For drift (3,y) from time zero in a finite-support trajectory confined
to either of the Eleven rank intervals of width 32, each east residue
has at least twelve entries. Consequently the exact necessary cyclic
traffic lists for 138 ≤ P < 148 are:

| Period | Profiles up to cyclic shift |
|---|---|
| 138 | (12,12,12) |
| 142 | (12,12,13) |
| 146 | (12,12,14), (12,13,13) |

This saturates all three residues at period 138. The bound is conditional
on rank width 32; it neither proves this width for general tails nor
asserts that any profile occurs.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0, using
compiled `ElevenCertified` and `ShortTraffic` and their dependencies.
