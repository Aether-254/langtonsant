# Nine four-band query times per occupied wall phase

Entry: `import BasinTailraceReport`. Sole external dependency:
`BasinSluiceReport`. Namespace `LangtonsAnt.Basin.Tailrace`.
Seven symbolic modules; no numerical search.

## Physical domain and counts

`physical` assumes `HighwayFrom s T P v`, finite black support,
P>0 and v.1=k>0. Use signed rank x+y (q=false) if v.2=−k,
and x−y (q=true) if v.2=k. Let L and H bound the P ranks
beginning at T, excluding the terminal phase. A least-period
hypothesis is unnecessary.

Count query phases, not distinct sites. Let A be the number
on the wall, R its cyclic starts (occupied x-residues modulo
k with missing predecessor), and S the number of these starts
whose successor is also missing. B is the number in the four
ranks adjacent to and including the wall. Z is the matching
peak count, not the entire second inward rank:

* Lower wall: rank L, band L,…,L+3, matching rank L+2 with
  x−1 in the occupied wall residues.
* Upper wall: rank H, band H−3,…,H, matching rank H−2 with
  x+1 in the occupied wall residues.

For either wall, `WallCost.cost` gives

    2(A+Z)+3R ≤ B+S,           9A ≤ B,
    28A ≤ 3B+5R,               33A ≤ 3B+5k.

For an occupied proper subset, the lifted run includes all its
selected phases and excludes both neighboring wall contacts on
the whole lifted trajectory. The singleton uses Catchment's two
boundary charges, a longer run Sluice's three. We reuse the
disjoint cyclic pools, with each trailing gap owned by the
previous occupied residue. A full wall has no starts or
singletons: the cyclic successor proof supplies 2(A+Z)≤B and
Estuary's 28k≤3B gives 9A<B. The upper-wall turn preserves the
actual phase selections and relabels the singleton list as well
as the starts.

## Necessary equality conditions

If 9A=B then `WallCost.equality` requires proper occupancy,
equality in the first displayed inequality, and **every actual
run** to have either size 3 with exactly 9 matching phases or
size 5 with exactly 16 matching phases. `WallCost.tight` with
the corresponding `Estuary.Wall` further gives S=0 and, writing
J for the number of length-five runs,

    A=3R+2J,             Z=9R+7J,            6A≤5k.

The empty wall is included: A=Z=R=S=0 and 9A=B then requires
B=0. No nonempty equality case is asserted to exist.

## Combining the two walls

For L+7≤H, let E, M, N and D be the sums of A, Z, R and S
over the two walls. Let C count the intervening phases, ranks
L+4 through H−4 (empty at span seven). `Combined` gives

    2(E+M)+3N+C ≤ P+D,       9E+C ≤ P,
    28E+3C ≤ 3P+5N,          33E+3C ≤ 3P+10k.

The span hypothesis is only for the disjoint sum.

## Replay

Lean 4.36.0; supply the dependency and its prerequisites on
an absolute LEAN_PATH. `bash check.sh --direct` rebuilds the
sources serially and prints their axiom audit.
