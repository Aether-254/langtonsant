# Finite physical triggers from chronological cut observations

With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldCatalogue.olean` and its dependencies.
The six strict modules are rebuilt in a temporary directory and all
axiom reports compared. Names are in `LangtonsAnt.FreshPieces.Fold`.

## What is observable

`Snapshot s X Y l t` requires an initial position strictly left of X
and initially white cells at x≥X. At time t>0 the ant has just entered
X from X−1. The chronological heights of **all** such entries through
t are exactly `(0 :: l).map (· + Y)`; Y is the first height. Repeated
entries at the same height count separately. No future hypothesis,
in particular no promise of permanence, enters this definition.

* `Snapshot.restore` reconstructs the entire eastern board and the
  east-arrival records at every farther cut from the prepared list.
  `Snapshot.last_iff` characterizes permanence by survival of the seed.
* `Snapshot.trigger`: if the list passes `test v P`, this is the
  final arrival, and `HighwayFrom s t P v` holds starting at t itself.
* `Snapshot.patch` and `Snapshot.project` propagate snapshots over
  arbitrary finite patch chains without assuming survival. In the
  successful-test case `Snapshot.future` predicts the exact permanent
  arrival time and full ordered list at every subsequent cut.

## Executable detection

`detects s X v P t` scans t steps, accumulating the arrival heights,
then uses the proved bit-mask checker. The initial position and white
half-plane are separate conditions for soundness. `detects_sound`
implies the translation at t. A cut cannot have two different
detection times, even for different displacement-period arguments.

Conversely, on a finite-support board every eastward translation
produces a detection on *every sufficiently far* cut for the supplied
period and displacement, not just when the period is least.
`detects_tail_iff` is the resulting existential characterization.
It gives no universal bound on the location of a hit or the time
to find one; it does not assert that all finite seeds translate.

## Two literal triggers

`Sample.forced`, `Sample.all_shifts` and `Sample.all_hits` apply when
the observed additional heights relative to the first are either:

    early  [4,0,0,2,4,4,8,2,4]
    late   [0,2,4,4,6,4,2,4,2,2,6,4,6,8,6,2]

The primitive translation is (2,2) in 104 steps. For each k≥0 the
same list has its last arrival at X+2k, time t+104k. At X+2k+1
the other list has its last arrival 2 steps later for an early
start and 102 steps later for a late start. The first height rises
by one per column. `Sample.early_schedule` and `Sample.late_schedule`
certify all these predictions on the physical trajectory.
