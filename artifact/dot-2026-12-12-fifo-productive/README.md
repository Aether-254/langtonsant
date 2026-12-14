# Finite criterion for a productive stream, including transients

With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldMatch.olean` and its dependencies. All
nine local modules are strictly rebuilt in a temporary directory
and their axiom reports compared. Names are in
`LangtonsAnt.FreshPieces.Fold`.

## Period, drift and even list size are not inputs to the bound

`Productive B l` means every successive list starting from l passes
the local finite test `live B`. It need not start on a circuit.
`productive_iff` identifies this infinite property with the finite
prefix through the following index, **inclusive**:

    D = floor((B+2)/4), a = D−1, K = floor((B−2)/4)+1,
    deadline B = a + floor((4R + (B−2)a)/(4K+2−B)) + 1.

Here R is the short-list reservoir of FoldCapacity. Natural subtraction
saturates at zero. A live start already requires B≥2.

* `ledger_bound` charges all east arrivals together in an arbitrary
  interval of columns, without a translation hypothesis.
* `Prefix.budget` charges the n lists at depths D through D+n−1.
  If live through index D+n−1, four times their total length is at
  most (B−2)(n+a). Prior launches cannot reach D, and each earlier
  positive cut consumes at least one east step too.
* `Prefix.open_bound`: if those n lists are distinct, their total
  deficit below K cannot exceed R. Together these inequalities force
  a collision by the indicated deadline. No estimate on the initial
  list length or preterminal history is used.

## Physical meaning

`Productive.survives` proves the terminal launch stays in the
half-plane. `Snapshot.progress` identifies every successive predicted
cut with its actual final arrival and full ordered list. Preparation
cannot touch cells at x≥D (`Settled.white`), so the same physical
records hold from depth D on the artificial seed itself.

`Productive.breakout` and `Snapshot.breakout` give a primitive eastward
translation starting by a predicted arrival of index below the
deadline, with displacement x-component ≤ capacity B and period
≤ B·capacity B. There is no requirement that l itself be periodic.
`Productive.mono` permits increasing the common horizon.

`Complete.productive_iff` characterizes productivity from a completed
cut by a common bound B on both preterminal reset durations and
successive final-arrival time differences at all subsequent cuts.
For a mere snapshot, permanence of the observed arrival must be
included as well (`Snapshot.productive_iff`).

`bounded_iff` identifies existence of such a bound with an eastward
translating tail, provided the initial position is strictly left of
the cut and the initial half-plane from the cut onward is white.
No finite-support condition to the west is imposed. The existential
bound is not a universal estimate for arbitrary starting boards.
The finite deadline is an upper bound, not a practicality claim.
