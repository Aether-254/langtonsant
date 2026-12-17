# Cyclic wall stability: equality requires triples

Entry `import BasinTideReport`. Direct dependency:
`BasinMillReport`. Namespace `LangtonsAnt.Basin.Tide`.
Four symbolic modules; no tables.

`physical` uses a finite-support state with a translating tail
from T of positive period P, positive east drift k and zero
drift in signed rank (x+y for q=false, x−y for q=true).
Assume the first P phases from T all lie in [L,H]. The walls
need not be reached.

For each wall separately, A counts its phases, B counts the
four ranks starting from it and going inward. Wall columns
modulo k are distinct. R is the number of occupied residues
whose cyclic predecessor is absent. Write m for each such
start's cyclic run length. Let E count runs of length other
than three, and F be the sum of |m−3|. `WallCost.price` gives

- sum of `Mill.rate m` ≤ B;
- 9A+E ≤ B and 27A+F ≤ 3B;
- 28A ≤ 3B+3R, hence 31A ≤ 3B+3k;
- 3R ≤ A+F, and A ≤ 3R+F unless the entire residue set is full.

The empty and full walls have no starts. In the full case an
independent estimate 28k ≤ 3B excludes equality at 9A. In
the proper case each maximal run has m<k, so its fence of
m+1 columns per rank is projected injectively to phases.
The upper quarter-turn preserves all run lengths, including
runs crossing the modulus boundary.

`WallCost.tight`: if 9A=B, **every** run has length three,
and exactly nine matching peak phases. Peaks are at signed
rank r+2d and matched by column minus d modulo k, with d=1
for lower r=L and d=−1 for upper r=H. Thus A=3R, there are
3A matching phases, and 4A≤3k. This is a necessary condition,
including the empty case, not a claim of realization.

For H−L≥7, `Combined` adds the disjoint lower and upper
costs: replace A,R,E,F by their sums and B by P minus the
central phase count (ranks L+4 through H−4). The space
estimate becomes 31A ≤ 3B+6k. Equality B=9A requires the
same triple restriction on both sides.

Replay: Lean 4.36.0, prerequisite chain on absolute LEAN_PATH,
then `bash check.sh --direct` for serial build and axiom audit.
