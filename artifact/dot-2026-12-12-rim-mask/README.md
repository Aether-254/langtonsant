# Lossless removal of both rims from fresh west-return masks

After a west return from an initially white, confined diagonal suffix,
the signed row and column residues determine both outer rim bits.
Working from the farthest touched column back west, a row residue
recovers one rim and then the column residue recovers the other.

For a suffix of L columns and span W, the verified pack and unpack
functions therefore need only (W−1)·L bits, retaining the interior
levels and reconstructing both rims. No periodicity claim is made; this
is an exact structural reduction for search on wider strips.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-rim-mask/check.sh`.
