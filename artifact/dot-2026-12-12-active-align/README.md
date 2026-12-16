# A common aligned limit for phase-49 flips

Work in `LangtonsAnt.Bilateral.Active.Align`. Fix a state u in a single
seed entrance frame with `AgreesBelow 0 u highwaySeed.toState`. Old
sites with x+y>0 may be arbitrary. At index 104·(k+13)+49 on its
orbit, flip the current site. For k≥26 take the resulting orbit at

    epoch(k) = 52,421 + 104·(k−2)

moves **after** the flip. This gives `sample u k`. The archived
phase-49 check and `ActiveCorridor.safe` guarantee the reference path
before this time never queries x+y>0. No assumption is made about its
next read.

## An exact growing domain

`compare` and `pose` show that for every m≥k≥26, these two samples have the
same pose ((35,−41), south) and their boards agree **everywhere** on

    x+y ≥ 2−4k.

Outside the outbound strip, the two offset return templates agree at
the corresponding phase. On the hidden portion of the strip the
outbound wake is already frozen, and the returning reference never
visits those cells. This compares the whole domain. We then advance
the common last k−2 blocks and restore the same arbitrary old-side
perturbation. The x+y cutoff uses this fixed entrance frame; the
boards have not been recentered independently.

`limit u` takes each bit at a sufficient depth. `agrees` proves the
same domain statement against that one board. `windows` treats any
prescribed finite set. `local_run`, `local_read` and `close` give the
poses and reads of the actual aligned runs through every requested
finite prefix. In particular all j with j+8 ≤ 4k already agree.
No finite-support claim about the limit is needed.

## Global transfer requires more

With an additional lower bound on x+y along the **entire future**
of the limit, `transfer` matches every sufficiently deep sample for
all future times. A uniform such bound along some cofinal set of
samples is equivalent (`held_iff`). A positive-period physical
translation whose displacement has nonnegative x+y suffices.

`from_depths` passes a **fixed** canonical clock and displacement from
a cofinal set of samples to the limit. Conversely, if the limit is
standard with nonnegative-weight drift v from t, every sufficiently
deep flip is standard from epoch(k)+t with the same drift (`to_flips`).
Thus if arbitrarily deep flips were nonstandard, any standard drift
for this limit would have to have **negative** weight. No assertion
of such a failure or of unconditional recovery follows.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveCorridor` and its dependencies. Both local modules are rebuilt
and all 30 theorem axiom reports compared exactly.
