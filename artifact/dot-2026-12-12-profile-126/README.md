# Three-column traffic at the 42-clock boundary

Let a finite-support translating tail have period 126 and drift (3,y).
Count the eastward crossings with target x-coordinate in each residue
class modulo three, in cyclic order. The resulting triple is a rotation
of one of

    (11,11,11),    (10,11,12),    (9,11,13).

This is a necessary condition only. The unequal triples are not claimed
to occur. Likewise the transfer by itself does not imply equal counts.

Each class has at least nine crossings by the earlier nine-entry floor.
The three classes together use at most 33 east steps. In the new
42-clock transfer the offsets +2 and +5 coincide modulo three. Since
the two charges use distinct entries above eleven, any deficient
class and its cyclic predecessor must together contribute at least
22 entries. The remaining class is then exactly eleven.

`LangtonsAnt.FreshPieces.phase_east_at_126` and `Profile126.budget`
are in `Profile126.lean`. The general phase-count identity
`four_mul_phase_mass` gives 4(a+b+c) = P+6 at any period P. Run `bash check.sh <LEAN_PATH>` with the
precompiled `PeriodCutHistogram` and `AxisTenTransfer` modules and
their dependencies, using Lean 4.36.0.
