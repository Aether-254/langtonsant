# Single-rank pressure directly above a wall contact

Entry: `import BasinLagoonReport`. Direct external dependency:
`BasinEstuaryReport`. Namespace `LangtonsAnt.Basin.Lagoon`.
This is a symbolic proof using no new numerical tables.

Use a finite-support physical `HighwayFrom s T P v` with P>0,
v.1=k>0 and signed diagonal rank x+y when v.2=−k (q=false)
or x−y when v.2=k (q=true). Assume bounds L,H on ranks during
the P phases starting at T, excluding time T+P. Neither primitivity
nor a minimum wall separation is required. The two conclusions
are separate, not summed across potentially overlapping bands.

## Meaning of the bounds

`physical` gives both `Charge` conclusions. For a wall of rank r,
let A count phases on r. The selected columns are the x residues
modulo k of those phases; Estuary proves they are distinct.
Let R count selected columns without a selected cyclic predecessor,
zero for the empty and full circle. Let Z be the length of
`matching`:

* lower, d=1: rank L+2 and **(x−1) mod k** selected on L;
* upper, d=−1: rank H−2 and **(x+1) mod k** selected on H.

These are counts of actual phase indices, not of distinct sites.
A peak with the wrong residue does not pay. In either case
**3A≤Z+R** and **11A≤3Z+7R**. With the corresponding Estuary
`Wall`, `Charge.dense` gives **2A≤Z**, **4A≤Z+k**,
**18A≤3Z+7k**, and **11k≤3Z** if A=k. `Charge.whole` also
gives the two initial inequalities for the less selective count
of all phases two ranks inward. These are necessary conditions only.

## Proof outline

For a consecutive finite run of m≥1 selected columns, Dike.high
credits at least floor((11m−5)/3) distinct peak times. The first
two modules keep the exact single-rank and column membership
through disjoint joins. Each credited peak has its predecessor
column in the selected list, without assuming nonselection means
physical absence.

The Estuary padding by 2P+1 periods at each side gives at most
nR+2(2P+1)A finite starts. All credited times in that sample lie
within n plus a fixed number of periods, and project to the
specified peak residues. Uniformity in n removes the endpoint
errors. For the upper wall the signed quarter turn shifts columns
by −H on H but by −H+2 on H−2. `turn_matching` proves that
the transformed filter is exactly the original x+1 test.

## Replay

Use Lean 4.36.0 and `bash check.sh` with the published prerequisites,
or `bash check.sh --direct` with their checked modules on LEAN_PATH.
Replay builds the six sources in dependency order and audits all
public theorems.
