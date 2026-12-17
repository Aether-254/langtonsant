# All inward peaks pay, including the unmatched ones

Entry `import BasinCanalReport`; direct prerequisite
`BasinTideReport`. Namespace `LangtonsAnt.Basin.Canal`.
Six symbolic modules; no enumeration or computer search.

`physical` assumes a finite-support start, a translating tail
from T of positive period P, east drift k>0 and zero drift
in signed rank x+y (q=false) or x−y (q=true). Its first P
phases from T have ranks in [L,H]. Use either r=L, d=1, or
r=H, d=−1. Write A for wall phase count and B for phases
at ranks r,r+d,r+2d,r+3d. Y counts **all** phases at r+2d,
Z just those with (column−d) modulo k in the occupied wall
residues. `included`, `matched` and `cover` prove separately
that these are a sublist, Z≤Y, and Z+U=Y for U=`missed`.
R is the number of cyclic runs (occupied starts with a missing
predecessor), S the true singleton runs, E the runs of length
other than three and F the sum of |m−3| over run lengths m.

`WallCost` proves

- 2A+Y+Z+3R ≤ B+S;
- all `Tide.Cost` bounds with budget B−U, including
  sum of `Mill.rate m` ≤ B−U, 9A+E+U ≤ B,
  27A+F+3U ≤ 3B, 28A+3U ≤ 3B+3R, 31A+3U ≤ 3B+3k.

For proper occupancy, each run first obtains distinct **odd**
times, where odd refers to rank difference one or three, not
a universal time parity. Project them modulo P into its own
filtered pool. The pools are disjoint by cyclic ownership.
`pool` joins those lists with all wall and all inward peak
phases, which by rank cannot have paid any odd bill. A full
residue set instead has no unmatched peaks and uses cyclic
pairing plus the existing full-wall bound.

If B=9A, `Complete` gives the triple restrictions from Tide
and **all** phases two ranks in are matched, as a list and
pointwise at the appropriate signed offset; Y=Z=3A. The empty
case is allowed. No nonempty equality witness is asserted.

For H−L≥7, `Combined` sums both walls, with B replaced by
P minus the number of central phases at L+4 through H−4,
and the space estimate using 6k. Joint equality requires
`Complete` on both walls.

Use Lean 4.36.0 with prerequisites on absolute LEAN_PATH and
run `bash check.sh --direct` for strict serial replay and audit.
