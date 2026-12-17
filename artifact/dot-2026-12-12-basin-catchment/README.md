# Four-rank pressure from measured peak phases and disjoint halos

Entry: `import BasinCatchmentReport`. Direct external dependency:
`BasinAqueductReport`. Namespace `LangtonsAnt.Basin.Catchment`.
Nine symbolic modules; no new tables.

## Counts and bounds

`physical` assumes `HighwayFrom s T P v`, finite black support
at time zero, P>0, v.1=k>0. Use signed rank x+y (q=false)
when v.2=−k or x−y (q=true) when v.2=k. Let L,H bound the
first P query ranks from T, excluding the terminal phase.
No least-period hypothesis is used.

For each wall, let A count its query phases and R its maximal
cyclic starts (occupied x-residues modulo k with absent predecessor).
Z counts only matching peak phases. B counts all phases in a band
of four ranks.

* Lower wall: A at L, Z at L+2 with x−1 in the occupied wall
  residues, B at L through L+3 inclusive.
* Upper wall: A at H, Z at H−2 with x+1 in the occupied wall
  residues, B at H−3 through H inclusive.

Let U be the sum of floor(max(2m−5,0)/3) over the maximal
runs of lengths m. `WallCost.cost` proves

    2(A+Z+R) ≤ B,             8A+2R+2U ≤ B,
    9A ≤ B+R,                 10A ≤ B+k,
    26A ≤ 3B.

On an actual orbit, 26A=3B iff A=3R, Z=3A and B=2(A+Z+R).
`WallCost.equality` additionally concludes that the occupied
set is proper and every maximal run has length three and pays
exactly nine matching peak phases. These are restrictions, not
a claim that nonempty equality occurs. With full occupancy
R=0 and A=k>0, so 26A<3B. On the empty wall A=Z=R=0; equality
then requires B=0 as well.

If L+7≤H the two bands are disjoint. Summing A, Z and R across
the walls as E, M and N, and counting all remaining phases
(ranks L+4 through H−4) by C, `Combined` includes

    2(E+M+N)+C ≤ P,          26E+3C ≤ 3P,
    8E+2N+C ≤ P,             9E+C ≤ P+N,       10E+C ≤ P+2k.

No separation assumption is needed for either individual band.

## Ownership of times and phases

1. For a maximal run starting at c of length m<k, choose a
   sufficiently eastern representative x of c in the fresh
   half-plane. Every selected peak phase has a distinct physical
   time in the half-open slab [x+1,x+1+m). Their periods need
   not agree. `Weir.halo` now gives 2(m+actual peak count+1)
   distinct query times in the four-rank fence of this run.
2. In the lower frame, the address is the x-coordinate in ranks
   L through L+2, and the x-coordinate minus one at L+3. Its
   range is [x,x+m] inclusive. Times in a single fence with
   equal phase have equal rank, so the same address convention;
   their difference in x is a multiple of k. The width m+1≤k
   ensures injectivity, including the case m+1=k.
3. A phase with occupied address is owned by the run containing
   it. An unoccupied address in this window is the run's first
   gap; its occupied predecessor identifies the run uniquely.
   Thus distinct starts have disjoint phase allocations, even
   across zero or when just one gap separates runs. Only then
   are their charges added. The actual peak lists partition Z.
4. A full circle has no starts. Instead, the A+Z phases at ranks
   L and L+2 and their cyclic successors are pairwise distinct
   inside the band. The successor map is injective including the
   last-to-first wrap; successor ranks are L+1 or L+3. The
   upper-wall proof turns the frame, relabels starts by −H
   modulo k and preserves the actual matching phase list.

## Replay

Use Lean 4.36.0 and an absolute LEAN_PATH supplying the direct
dependency and all its prerequisites. Run `bash check.sh --direct`
for a fresh serial source rebuild and the complete axiom audit.
