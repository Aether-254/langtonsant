# Quadratic black moments characterize translating tails

For a finite-support Langton ant let Mx and My be the sums of x and y
over all black cells at time n. Lean proves:

* The trajectory has an eventually translating tail **if and only if**
  at least one of |Mx| or |My| has positive quadratic upper growth.
* Equivalently, a trajectory is nonperiodic exactly when **both**
  first moments are o(n²).

The initial support is represented by a duplicate-free list, so each
cell contributes just once. The statement uses integer inequalities:
positive upper growth means that for some fixed D, at arbitrarily late
times n one has n² < D times the absolute moment.

For the nonperiodic direction, the earlier sublinear radius bound
controls every visited or initially black point, and black population
can grow by at most one per step. For the periodic direction, the exact
moment formula has a nonzero quadratic coefficient in some coordinate,
because period drift is nonzero and black growth is at least eight.

This is an equivalent observable, not a proof that every orbit has
positive quadratic growth or that every translating tail is standard.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
`BlackMoment` and `PassageUpperSpeed` compiled.
