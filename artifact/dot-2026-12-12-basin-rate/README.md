# A six-per-column lower bound for steady discoveries

Import `BasinGrowth` for the physical and rank-class statements;
`BasinSurvey` also links the explicit square clock. Namespace
`LangtonsAnt.Basin`. Dependencies: `BasinBoxes`, `RippleClasses` and
(for the last module) `FreshVolume`.

Let a finite-support ant translate by v every P>0 steps after T and
write M=max(|vₓ|, |vᵧ|). Then:

* `occupied_floor`: the number of occupied classes modulo the **full**
  drift v is at least 6M. Concretely this is the length of
  `rankZeroReps P (readColor (run s T))`.
* `discovery`, `pays`, `window`: for some K≥6M, every sufficiently
  late P-step block contains exactly K first visits. Freshness always
  compares with all earlier queries in the original trajectory.
* `survey_rate`: given the explicit `Growth.Base` and `Growth.Gate`
  at B and k, the measured gain at T+Pk is at least 6M.
  `reach_volume` (all prefixes) and `survey_classes` (the gated gain)
  identify the two representations and need no finite-support
  hypothesis.

## Why the finite prefix cannot be charged twice

Work from the tail onset, whose board still has finite support. Rotate
so the first component d=M is positive. The case M=0 is trivial.
For every residue 0≤c<d, choose a column X≡c beyond both the initial
support of that tail and all its poses at times less than 2P².
The tail eventually passes X+9. Each site (X,y) hit there has an
earliest visit t=Pk+i with 0≤i<P and k≥2P, so the full rank-zero
formula applies to phase i. The label

    (x mod d, d·y − vᵧ·x)

is unchanged by whole drift translations. Thus every one of the
six heights from `Basin.six` has a representative with this residue,
and distinct heights at X have distinct second labels. This proves
`six_residue` without assuming the first visits occur in a common
physical period. Different residues are disjoint. Summing across
them by `Basin.accumulate` gives the total. The earlier
`Ripple.Fibre.occupied` equivalence transports the gain back to the
entire initial trajectory. There is no assertion of sharpness.

Use `bash check.sh --direct` with prebuilt dependencies on LEAN_PATH,
or `bash check.sh` in a checkout with the modules exposed to Lake.
