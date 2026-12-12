# Uniform logarithmic lower bound on visited radius

Any trajectory segment on any initial board contained in a square
of integer radius R has elapsed length N bounded explicitly by

    5 N · 6^(2R) ≤ 48(4R+8)·11^(2R),
    N ≤ 40(R+2)·4^R ≤ 2^(3R+7).

In particular every window, at any starting time and for any square
center, must leave that square by time 2^(3R+7)+1. This bounds the
largest visited radius, not the endpoint radius or signed drift.
No assumption on finite support, periodicity, or later behavior
is used.

Run `bash check.sh <LEAN_PATH>` with the previously checked
DwellGrowth module and its transitive dependencies.
