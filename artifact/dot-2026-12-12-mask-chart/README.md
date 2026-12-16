# Exact local refutation charts for compressed record masks

Entry point `import ChartSolver`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart`.
Replay with `bash check.sh PATH` where PATH provides **TurnPair** and its
dependencies. All results are symbolic. No concrete graph is scanned.

For any literal input mask l set m = shrink l, C = Punch.Bright.card m and
f = advance m. The existential certificate theorem is

    exact_negative l : (¬ Occurs l) ↔ ∃ t, verify (shrink l) t = true

This is global nonexistence of the prescribed **record mask**, as in
`Spindle.occurs_iff`. It does not test an individual board's eventual
behavior or exclude unrelated masks. A failed check of one supplied table
does not establish occurrence.

## Local verification

A certificate t is an array of exactly C pairs of naturals (r z, b z)
both less than C. They give the distance to a chosen stop and its address.
The verifier checks each z in [0,C), with a single outgoing edge lookup.
Each successor is in range by `Spindle.closed`.

* At a sink, require (r z, b z) = (0,z).
* For an edge z → y with r z positive, require r z = r y + 1 and b z = b y.
* For an edge z → y with r z = 0, require b z = b y = z. This is a cycle
  break. Compute k = r y + 1; require the separate terminal
  `stamped m z k` test to **fail**.

The distance and address comparisons are local to the two rows. Only
the last case invokes the existing physical record check. That check
uses a k-dependent window; this is not a claim of constant cost per
row. Neither bounded walk search nor the reference generator `make`
runs inside `verify`. Out-of-range lookups extend the chart by trivial
sink rows. `inspect_iff`, `outside` and `verify_iff` prove the specification.

## Why one failed stamp suffices per cycle

Without the stamp condition the rules define a `Guide`. Rank induction
shows that b z is reached in exactly r z steps. A break therefore returns
to itself after k steps, with no shorter positive return (`circuit`).
Every cycle reaches a break before finishing its first lap (`selected`),
and that is its unique break (`selects_only`). This is not the
acyclicity criterion: cycles may remain in the original graph.

A circuit still needs a successful terminal stamp to witness the literal
mask. `same_stamp` transports this condition in *both* directions by
acceptance invariance and the remaining portion of a lap. Thus one
failed stamp excludes the entire circuit. `positive` and `negative`
give both directions for any guide; `periods` and `words` also recover
all true periods and phase-ordered primitive read words at successful
breaks, using rotations by whole graph strides.

The ordered lists charged to the breaks have no repeated vertex even
across distinct breaks. Their union consists of precisely the vertices on
cycles (`census_iff`). Consequently the sum of all claimed first returns
is at most C (`total`, `budget`). This bounds the sum of k values, not
the runtime or the number of physical ticks.

## Completeness

`make` constructs a guide by cutting the outgoing edge of the least
vertex on every cycle. The remaining graph is acyclic. Its bounded
distances and endpoints produce a chart; `claims` identifies its cuts
exactly. A supplied certificate need not choose the least vertices.
`deterministic` gives the equivalence for the canonical chart itself.
The reference generator is finite but can be impractically large.
