# One-way preservation of query coincidences

Import `SignTraceGrid`, namespace `LangtonsAnt.SignTrace.Grid`. With
Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute compiled
paths for `SignTraceDelta` and its dependencies. The script rebuilds
nine modules in a fresh directory and compares the axiom audit. Verify
files with `sha256sum -c SHA256SUMS.txt`.

## Exactly what scalar observations recover

Let q(t) be the site queried at time t, before turning and flipping.
H(a,k) is the Hamming distance of the two complete boards at a and a+k,
always finite, including on boards of infinite initial support. Let
down(a,j) indicate H(a,j+1)<H(a,j). The elementary identity `adjacent`
is

    q(a+j+1)=q(a)  iff  down(a,j+1) ≠ down(a+1,j).

These two signs refer to the **same query** with adjacent reset boards.
Those boards differ only at q(a). Hence all lengths 0 through n, at
every starting offset on each of two aligned suffixes, agree iff their
site-coincidence relations agree for separations strictly below n
(`window`). There is no fixed-horizon extrapolation. With all lengths,
the full metric agrees iff the partitions of query times into equal-site
classes agree (`partition`). This transfers pointwise transience; late
raw-read agreement additionally follows given finite active initial ink
on both sides and transience on one (`align`).

## A criterion with no preselected drift

Fix P. `Forward s T P` means that for every i,j≥T,

    q(i)=q(j)  implies  q(i+P)=q(j+P).

The converse is **not** imposed. `Carries` expresses exactly this rule in
terms of the displayed scalar comparisons (`scalar`). On an arbitrary
board, existence of such a T is equivalent to eventual P-periodicity
of the whole reset metric: for some V, H(a+P,n)=H(a,n) for all a≥V and
all n (`metric`). On a finite-support board both are equivalent to
existence of a physical translation of period P (`finite_board`,
`reset_period`, `carries_iff`). These are eventual existence statements;
the three starts need not coincide. P=0 gives only tautologies.

## Why the one-sided rule suffices

For P>0, take any d dividing both 4 and P.

1. Two visits to one site at equal phase mod P would have gap D a
   positive multiple of P. Preserving equality under P-shifts forces
   all returns at times i+kD. Between them the head remains in a fixed
   finite square, contradicting escape. Thus site and phase already
   identify time. The mod-4 site clock sharpens this to at most P/d
   visits per site in the suffix (`trap`, `injective`, `visits`).
2. A reverse failure is a pair of distinct sites merged by the shift.
   Two such pairs with equal ordered phase residues would align by a
   P-multiple shift of the earlier one. Site/phase injectivity forces
   their other endpoints to align too. A positive shift would already
   preserve equality, a contradiction (`ordered`, `unique_defect`).
3. The second endpoint has the same residue mod d as the first but a
   different phase mod P, leaving P/d−1 choices. Accounting for both
   orders gives at most P(P/d−1)/2 unordered failures (`mergers`).
   For P=104 these bounds are 26 visits per site and 1300 failures.
   The exact first metric-periodic start **at or after T** is T if
   there are none, otherwise one after the largest earlier endpoint
   (`stable`). The finite roster is existential; this is not an
   algorithm to recognize its completion or a bound on the last time.
4. Up to here finite support is unnecessary. Once the metric repeats
   from V and the two reset colorings at V and V+P have finite contact
   deadlines D,E, raw reads repeat from max(D,E−P) and a physical
   translation holds there (`translation_at`). Pointwise transience
   from step 1 propagates even one finite deadline to all shifts
   (`one_deadline`). Finite *active* support, only finitely many
   initially black sites ever queried, suffices (`criterion`).

No eventual preservation or physical translation for every ant is
asserted here.
