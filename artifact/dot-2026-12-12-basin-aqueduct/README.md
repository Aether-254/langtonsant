# Three matching inward phases per wall contact

Entry: `import BasinAqueductReport`. Direct dependency:
`BasinCisternReport`. Namespace `LangtonsAnt.Basin.Aqueduct`.
Four symbolic modules, no new numerical search.

## Hypotheses and exactly what is counted

`physical` assumes a finite-support `HighwayFrom s T P v`
with P>0, v.1=k>0. Use signed rank x+y (q=false) if v.2=−k
or x−y (q=true) if v.2=k. Let L,H bound the first P ranks
of `run s T`; the terminal phase is excluded. The resulting
`WallCost` applies separately to the two walls. It does not
require a minimal period or a bound on H−L.

For either wall, A counts phases on the wall, also the number of
occupied x-residues modulo k. R counts the cyclic starts: occupied
residues with an unoccupied predecessor. On the lower wall, Z counts
only phases of rank L+2 whose x−1 residue is occupied at L. On
the upper wall Z counts only phases of rank H−2 whose x+1
residue is occupied at H. In particular Z counts **phases**, not
distinct sites and not all times on the second inward rank.

## Bound and equality

The cyclic starts label maximal consecutive runs of occupied
residues, including runs that cross zero. Their lengths are m.
Each run pays at least

    charge(m) = 3m + floor(max(2m−5, 0)/3).

This is 3 for a singleton, 6 for a dimer, and the earlier
Dike price for m≥3. `WallCost.cost` includes

    3A + sum over runs of floor(max(2m−5, 0)/3) ≤ Z,
    7A ≤ 2Z + 3R,          10A ≤ 2Z + 3k.

For a proper subset of the residues, `Shoal.complete` gives a
permutation of all matching phases by concatenating the run bills,
and `Shoal.total` gives the sum of run lengths A. Full occupancy
has no cyclic starts and is treated separately by the strictly
stronger 11k≤3Z, not by an empty decomposition. The empty wall
has A=Z=0.

`WallCost.equality` characterizes equality Z=3A on an actual
tail: the occupied set must be proper and every run must have
length 1, 2 or 3 and pay exactly 3m matching phases. Conversely
these conditions on actual bills imply equality. In that case
A≤3R and 4A≤3k. These are restrictions on possible equality;
no nonempty realization is asserted.

## Replay

Lean 4.36.0 with the dependency and its prerequisites on an
absolute LEAN_PATH. Run `bash check.sh --direct` to rebuild
the four modules serially and audit the exported theorems.
