# Locking the clocks of two actual sweeps

Work in `LangtonsAnt.Bilateral.Active.Spacing`.

## Non-overlap with all framing data fixed

A sweep is a `Sweep.Trip` of one fixed source and one fixed normalized
patch c with the **same** entrance data a,d,x. Compare two such trips
with fixed base depths and return delays b,t and fixed endpoint q,f.
The first starts at snapshot n and has parameters b+m,t+104m;
the other starts at l with b+u,t+104u. These are literal trip
hypotheses, not equivalence up to a translation or word label.

The outward read stretches start at n+a and l+a. Each has length
`phase49Time` of its depth, at least 1,401 even at depth zero.
`separation` proves

    n < l  ⇒  n + phase49Time(b+m) < l + 104.

Indeed, if the later start still left ≥104 reads in the first
outward stretch, both stretches would cover the 104 reads before
the earlier bend. A different bend time would require that earlier
read to be both black (first actual mismatch) and white (the other
still-standard tape, by comparison 104 steps earlier). A common bend
fixes the start of the return word. Its first mismatch then fixes the
return duration, hence m=u. This forces n=l (`shared`). The earlier extra
mark must lie within coordinate radius floor((l−n+470)/52) of its
entry origin x (`radius`) in that normalized frame.

## From selected sweeps to every occurrence of one profile

`isolate` gives gaps tending to infinity on the selected clocks of
`Sweep.Deep`. More strongly, fix a duplicate-free list xs of points.
At snapshot n center on the head and rotate the heading to north.
`Holds s xs n` means every xs site is then black and used in the
future (including the current instant), and there is room for at
most one additional active site. Inactive black marks are irrelevant.

If s has no nonzero translating suffix and the literal north-facing
origin board with **exactly xs** black is eventually standard,
`profile` proves that for every desired gap D, **all** sufficiently
late occurrences of Holds are pairwise separated by at least D.
If these occurrences are cofinal they form the entire selected class
of a patch: a fixed additional active point cannot recur there because
there must also be an active mark escaping every fixed finite region.
`floor` specializes the result under Floor k and xs.length<k.

The statement is for one profile, not yet a uniform density estimate
over a roster. It does not claim eventual absence.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveSweep` and its dependencies. Both local modules are rebuilt
and all 14 theorem axiom reports compared exactly.
