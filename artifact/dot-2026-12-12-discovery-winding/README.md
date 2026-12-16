# Winding from simple query prefixes

Import `SnowWindPhysical`. Namespace:
`LangtonsAnt.Oblique.Clock.Snow.Winding`.

## Statements

Let N count the queries in [0,N), V the number of distinct queried
sites and W the number of initially white sites among these. Assume
V=N. No condition is imposed on the head position at time N:
it may be a previously queried site.

* `quadratic` gives **(2W−N)² ≤ 16(N−1)** for N≥2, on any board.
  `arbitrary` covers every N with 16 max(N−1,0)+1.
* On a finite initial board described by a list of B black cells,
  `finite_linear` gives RN ≤ N + 2RB + 4R² for every natural R.
  `finite_square` gives **max(N−2B−8,0)² ≤ 32B+48**. Repetitions
  in the black list are harmless. These constants are not asserted
  optimal.

## Method

`Path.lift` is a discrete turning identity. For the chord from an
earlier query to a later one, count signed crossings of the north
ray x=−1/2, y>0. No lattice vertex lies on that ray. Adjacent chord
squares avoiding zero have equal crossing counts along the two
routes around the square. Summing this relation gives the interior
turn excess, with the two moving endpoints and their edge labels.

`flux` uses clipped height to pay for a crossing. A positive shortfall
can occur at most once at any given height on each moving chord arc.
Horizontal departures have constant checkerboard phase, which saves
one parity of heights. The exact phase terms and boundary charges
give `Path.linear` after rotating the first outgoing edge south.
Reflection exchanges the turn signs. Rounding R then gives the
quadratic estimate.

The path argument is geometric and does not assume the ant's read
rule. The final adapter uses the rule only to identify the physical
directions and to relate turn signs to initial colors on fresh visits.

Run `bash check.sh` to verify the manifest, strictly replay the
Lean sources, and compare the standard-axiom audit.
