# An isolated adjacent pair costs at least six peak queries

Entry: `import BasinCisternReport`. Direct prerequisite:
`BasinDockReport`. Namespace `LangtonsAnt.Basin.Cistern`.
All six modules are symbolic proofs; no new tables are needed.

## Physical statement

Take a finite-support `HighwayFrom s T P v`, P>0, v.1=k>0.
Use signed rank x+y (q=false) if v.2=−k or x−y (q=true)
if v.2=k. Let L,H bound the ranks of the P query phases starting
at T, excluding the terminal phase. `physical` gives `Dimer` on
each wall, for every **maximal** cyclic run of two occupied
residues c,c+1 modulo k in the full wall list.

* On rank L, its own matching bill contains at least six
  distinct phases of rank L+2 with x−1 in this run.
* On rank H, its own matching bill contains at least six
  distinct phases of rank H−2 with x+1 in this run.

These are counts of query times projected to phases, not of
distinct points. The full physical argument precedes projection:
`Dock.line` rules out both neighboring wall sites for the entire
recentered orbit. `Strand.projected` injects times from the
half-open slab of two peak columns into the selected phase list
because 2≤k. Turning the upper wall shifts labels by −H, negates
rank and reverses q before applying that same projection.
No claim is made about an arbitrary adjacent pair inside a
longer run, or that six is attained.

## Why the five-query case is impossible

`six` also applies to a nonperiodic trajectory with the explicit
`Buoy.Line s q x r 2` hypotheses. Under the contrary peak
capacities, the Dock junction forces BWWWWBWWWWB. The earlier
peak has capacity three, and the later peak has capacity two.
The initial west margin and the unit speed bound leave at least
two earlier ticks. Number the eleven reads from t+2 through t+12.

The two queries at t+1 and t+13 are at exactly the same point,
the hub of a square (`frame`), not just in the same residue.
If both are white, a black read of that hub must occur strictly
between them. This accounts for possible intervening visits.
The only black reads there are at t+2, t+7, t+12, each at a
point different from the hub. Thus one hub read is black.
If the one at t+1 is black, time t visits the later peak, which
is already queried at t+8 and t+12. If the one at t+13 is
black, t+14 revisits the early peak, already queried before
t+2 (initially white, then black at t+2), at t+2, and at t+6.
Both cases exceed the corresponding capacity (`bridge`, `clash`).

## Replay

Use Lean 4.36.0, with the prerequisite and its transitive
dependencies available on an absolute LEAN_PATH. Run
`bash check.sh --direct` for a fresh serial source rebuild
and the axiom audit. No generated proof data are required.
