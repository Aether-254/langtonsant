# Where can active starting marks be?

Import `InkHull`, namespace `LangtonsAnt.Oblique.Clock.Ink`.
Let the ant translate from time T with positive lag P and drift v.
The T+P base positions here are those **just before** the first T+P
turns, including the transient. All radii refer to the initial
head, not the head at T.

## Geometric bound

`active` proves that, on a finite initial board, every **initially
black point p ever queried** satisfies

    q_i + k v = p,     p + l v = q_j
    i,j < T+P,         k,l ≥ 0 integers,

where q_i denotes the position at time i. Thus p lies on an actual
drift segment between two base positions, not just in the bounding
rectangle. `Hull.ceiling` transfers any affine upper bound on the
base positions to p. `Hull.radius` gives the quick universal bound
floor((T+P)/2) for its Chebyshev distance from the initial head.
This is a spatial restriction, distinct from the temporal deadline
in LedgerActive. Unqueried marks can be arbitrarily far away.

## A dichotomy even for infinite colorings

`obstruction` makes **no finite-support assumption** about the source.
A finite initial coloring with exactly the same infinite read stream,
allowing another initial pose, fails to exist if and only if

    ∃ n ≥ T, ∀ k ≥ 0:
      at time n+kP the site is visited for the first time
      and its read color is black.

The same n must work for all k. It may be later than the first
periodic block. In this obstruction infinitely many distinct
initially black sites would be needed. Equal reading streams
have the same first-visit pattern after normalizing the pose.

Conversely, in the absence of this obstruction, consider the first
visit n to a black point. If no forward translate of the point is
in the base positions, each time n+kP must also be a first visit:
any earlier coincidence would either come from the base block or
translate back to an earlier coincidence one period before. This
would give the obstruction. Hence the sandwich bound still holds,
and `clip` constructs a finite witness simply by retaining initially
black cells in the stated square and whitening everything else.
`finite_iff` proves both directions. No eventual translation is
inferred for an arbitrary unclassified input.

Run `bash check.sh` to verify the manifest, rebuild with Lean 4.36.0,
and compare the axiom reports.
