# Exact quartic law for the black-cell variance numerator

Let L be the number of black cells, M the sum of an additive coordinate
f over those cells, and Q the sum of f squared. Lean checks the exact
quartic formula for **12(LQ−M²)** at each fixed phase of a translating
tail. As a polynomial in elapsed periods k, its leading coefficient
is **g² f(v)²**, where g is period growth and v is period displacement.
The four lower coefficients in the proof are explicit.

Since L grows as gk plus a constant, this polynomial identity implies
that the ordinary population variance divided by k² tends to
f(v)²/12. This is a consequence of the exact checked formula,
conditional on a translating tail. No identification of the full
spatial distribution or universal capture is asserted.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `SquareMoment` and its dependencies.
