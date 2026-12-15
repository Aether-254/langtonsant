# The exact discovery price at every slope from 3/5 through 5/8

Import `SnowTariff`, namespace `LangtonsAnt.Oblique.Clock.Snow`.
For a finite initial state let B be its number of distinct initial
black sites, and V(n) the number of distinct sites queried in [0,n).
There is no assumed translation, heading or initial position.

Take natural p,q with 3q ≤ 5p and 8p ≤ 5q. For q>0 this means
3/5 ≤ p/q ≤ 5/8. At **every** fixed B the maximum of

    q V(n) − p n

over all such starts and all n is

    (6q−8p) B + (7q−8p if B=0, otherwise 4q−3p).

`ceiling_at` gives the upper bound, `attains` supplies an exact
finite witness, and `fixed` is the sharp criterion for any uniform
intercept. The witnesses are the blank opening at n=8 for B=0 and
`Rail.odd` at n=8B+3 for B>0. In particular 5V=3n+6B+11 is attained
for every B (`hail_maximum`).

Equivalently, for natural a,b the uniform inequality

    q V(n) ≤ p n + a B + b

holds if and only if all three inequalities hold:

    a ≥ 6q−8p,   b ≥ 7q−8p,   a+b ≥ 10q−11p.

Proof: nonnegative coefficients 5q−8p and 5p−3q combine the
verified endpoint bounds. No claim about an asymptotic optimum
for one fixed infinite trajectory is needed.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
