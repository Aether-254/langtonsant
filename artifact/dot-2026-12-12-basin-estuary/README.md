# Cyclic starts on exposed translating walls

Entry: `import BasinEstuaryReport`. Direct external dependency:
`BasinDeltaReport`. Namespace `LangtonsAnt.Basin.Estuary`.
This is symbolic; there are no new computational tables.

For a finite-support physical tail `HighwayFrom s T P v` with
P>0 and v.1=k>0, take signed rank x+y for v.2=−k (q=false)
or x−y for v.2=k (q=true). Bounds L,H on the P ranks starting
at time T need not be tight. The phase list excludes the terminal
time T+P. No least-period hypothesis is used.

## Single-wall and two-wall statements

* `physical` gives both `Wall` conclusions, even if their bands overlap.
  Let A count phases on one wall and B all phases within four
  ranks of that wall, **including** the wall: [L,L+3] or [H−3,H].
  Let l be the list of original x residues modulo k of the wall
  phases. A start is x in l for which (x−1) mod k is absent
  from l. If R counts starts, **8A≤B and 28A≤3B+8R**, with
  **A+R≤k**. The first term is inherited from Delta. The latter
  two imply 36A≤3B+8k, and can be sharper for clustered columns.
* `Price.unique` and `Price.card` show l is duplicate-free and
  has length A. R counts selected columns, not phase multiplicities.
  `Price.zero` gives R=0 exactly for the empty or full circle.
  `Price.saturated` equates fullness with A=k for k>0;
  `Price.solid` gives **28k≤3B** in this case. There is no
  artificial start at residue zero, including k=1.
* If H−L≥7, let E=A_low+A_high, U=R_low+R_high, and let M count
  phases on the central ranks [L+4,H−4]. Then
  **28E+3M≤3P+8U** and **E+U≤2k**. These are necessary conditions
  only, not assertions of existence or classification.

## Boundary and sign details

For the lower wall, `cyclic` needs only an initially white eastern
half-plane and Delta.March. The first P x-coordinates lie within
P of the starting x. Matching residues therefore lift to actual
contacts after at most 2P+1 periods in either direction; the proof
includes the neighboring-column offset. For identical residues,
exposure at a sufficiently shifted site forces the query times
equal. Reduction modulo P then identifies the original phases.

Take n middle periods in a slab padded by 2P+1 periods on each
side. The finite count of starts in the **selected** sample is
at most nR+DA, D=2(2P+1). Indeed, each of n(A−R) distinct inner
linked columns has its predecessor in the padded selected sample.
No chronological order of the two contacts is assumed. The Dam
fence bounds from Delta apply including all later returns, so the
error is independent of n. `finite` records the exact charged
inequality and `cyclic` removes its fixed terms.

For the upper wall, the quarter turn sends a column x on rank H
to x−H. `turn_columns` and `turn_starts` transport both lists
back to the **original x coordinates**, preserving cardinality
and the cyclic predecessor test. Only the finite-support state
at T is used to obtain the necessary fresh domains.

## Replay

Use Lean 4.36.0 and `bash check.sh` with the published prerequisites,
or `bash check.sh --direct` with their checked modules on LEAN_PATH.
The direct replay checks all six sources in order and audits the
public theorems.
