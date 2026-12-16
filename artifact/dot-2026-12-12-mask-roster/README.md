# The exact attainable physical-period roster of one record mask

Entry point `import RosterDecide`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
Use `bash check.sh PATH` with **PanelSolve** and its dependencies.
The replay is symbolic; no concrete roster is enumerated.

## Question and executable

Given a list l of untagged record bits, require a legitimate initial
enclosure and a trajectory with the ordered mask l repeated exactly
from some departure T. The mask must be nonempty; T, board and heading
are not prescribed. What **least positive eventual physical periods**
can this same trajectory have, over all such realizations?

* `roster l` is a finite list of exactly these periods (`roster_iff`).
  It need not be sorted or duplicate-free. Membership is the Boolean
  `admits l P` (`admits_iff`). `Minimal` compares with translations
  beginning at *any* time, with *any* displacement.
* `multiple l R` separately tests existence with an eventual translating
  period R that need not be least (`multiple_iff`); at R=0 the zero
  shift is permitted. No claim concerns an individual untested orbit.
* We shrink the proposed list to its literal primitive prefix m with
  unchanged phase and use its even stride L=2p, fee a, bound N=limit p a
  and marked departure d=anchor m. `pool m` retains **all** successful
  indices 0≤r<N, each paired only with its first positive matching
  stride k. The global selector alone would not prove completeness.
  Every retained pair contributes P=Lk and is itself certified by
  `pool_witness`: its seed translates immediately with that least period
  and its tight enclosure realizes l from departure P+(L−d−1).

## Completeness and timing for each original source

`original` works for **each** view with legitimate initial ink
enclosure and exact ordered mask l from the given departure T. It
produces a retained (r,k) and i≥0, k>0, i+k≤N. At state time

    U = T + d + 1 + L(p+i),

the original trace has the same infinite read tail as the normalized
seed from time zero. The argument rotates the source to face east,
crops a bounded transcript, and restores the original read sequence.
The first successful stride is no later than the original finite
fingerprint collision. With B=L(p+N) (`deadline m`),

    T ≤ U ≤ T+B,     U+P ≤ T+d+1+B,     0 < P=Lk ≤ LN.

The actual original poses translate from U, by their own displacement
`vector v.s U P`; U is not claimed earliest. The read equality
transports every eventual period both ways across the change of
origin (`Aligned.echo`). The arbitrary-board read/physical bridge
therefore preserves the entire eventual translation spectrum, not
only a single upper bound. On this original trajectory the possible
read or translating periods, even taking arbitrarily late starts,
are precisely the multiples of P.

The procedure gives a terminating existence decision, not a practical
cost claim, a proof that any particular list occurs, or a solution of
capture on a prescribed arbitrary seed.
