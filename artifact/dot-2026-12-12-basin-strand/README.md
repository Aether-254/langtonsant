# Direct pressure on each cyclic subrun

Entry: `import BasinStrandReport`. Direct external dependency:
`BasinLagoonReport`. Namespace `LangtonsAnt.Basin.Strand`.
No numerical tables are added.

For a finite-support physical `HighwayFrom s T P v` with P>0,
v.1=k>0 and v.2=−k or k, use the stationary signed rank x+y
or x−y respectively. Let L,H be bounds for the P phases from T
(excluding T+P). `physical` gives a separate `Profile` for each
wall. No wall separation or primitive period is required.

## What the window counts

Fix a wall r, with d=1 at L and d=−1 at H. Its selected columns
are x modulo k on rank r. A `Block` of length m from c requires
each integer in [c,c+m) to represent a selected residue. It may
cross residue zero; c is any integer. The matching `bill` counts
indices 0≤i<P on rank r+2d whose x−d lies in that cyclic window.
Thus it uses x−1 at the lower wall and x+1 at the upper.
`window` proves the modular test agrees with the half-open interval;
`narrows` places this list inside the corresponding Lagoon filter.

For **1≤m≤k**, write Z for the bill length.

* `Profile.plain`: **Z≥floor((11m−5)/3)**. The block need not be
  maximal. The first four costs are 2, 5, 9 and 13.
* `Profile.inside`: if the extended interval [c−1,c+m+1)
  is selected, **11m≤3Z+4**. Only the central m lanes are
  charged. The extended interval may be longer than k.
* `Profile.solid`: for m=k with all columns selected, **11k≤3Z**
  by the full-circle bound in Lagoon. `whole` and `block_filter`
  identify this case with full occupancy and the entire rank r+2d.
* `Profile.single` specializes m=1. `Profile.wrap_pair` explicitly
  checks the pair k−1,0 for k≥2, even when k=2.

## Why reduction modulo P is injective

Every selected residue lifts to a contact at each sufficiently
far eastern copy. `lift` chooses a substitute start x congruent
to c, making the whole block physical with an initially white
east margin. Dike's run or interior argument yields distinct
query times at rank r+2, in **[x+1,x+1+m)**. They need not lie
in a common period. If two have the same phase modulo P but
different copy numbers, the x coordinates differ by at least k.
The half-open window makes this impossible even at m=k.
`distinct`, `projected`, and `full_projection` formalize these
steps directly, without an asymptotic loss.

For the upper bound a quarter turn shifts the start c by −H.
It shifts x by −H on H but by −H+2 on H−2. `shift_bill`
proves that the original upper bill, with offset d=−1, is
the identical list of phase indices.

## Replay

Run Lean 4.36.0 `bash check.sh` with the published prerequisites,
or `bash check.sh --direct` if the prerequisites are already checked
and on LEAN_PATH. The six modules are rebuilt in order, then the
public declarations receive an axiom audit.
