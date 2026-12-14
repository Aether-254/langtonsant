# An eventual pointwise floor of seventeen black cells

For every initial state `s`, `LowBlack.eventual_seventeen s : Floor s 17`.
At every sufficiently late time there are at least 17 distinct black
cells. This is about **total** support. It does not raise the lower
bound outside arbitrary finite sets from 16, prove divergence, or
establish an eventual highway.

Two finer statements for cofinal clusters of finite seeds:

* `Cluster.empty_eighteen`: an empty persistent core forces cap ≥ 18.
* `Cluster.seventeen_singleton`: at cap 17 the persistent core is
  exactly one cell. This does not assert existence of such a cluster.

## Argument

At cap 16 the previous excess theorem forces an empty persistent
core. Argue against an empty core even at cap 17. In the reversed
blank frame one far mark lies on the southwest blank comparison at
its first extra contact. The forward blank comparison supplies a
distant northeast mark. Both are present in the **same** snapshot.

On either axis the outer seven negative lines cost eight marks and
the far positive half-plane costs eight. An intervening negative
exterior line would contribute a disjoint pair, exceeding 17. Repeating
the estimate with the outer three lines costing six leaves room for
at most one further occupied negative exterior line. Around the
southwest corner of the black support, changes are therefore confined
to a product of the first three lines and at most one extra of the
next four on each axis. The extra row and column need not be adjacent.

The exact phase minima locate one of 32 placements. The stencil is
computed at step 832 from the translated standard seed and checked
in four 208-step pieces. The initial comparison covers the half-plane
of weight at most 48; the calculation refuses to read outside that
half-plane or the 33×33 crop. Each previously unresolved read allows
either the standard bit or its complement; only a discrepancy can
select an extra line. The checker remembers all resolved cells.
It forces departure through the south or west within 2,360 steps.
The remaining time is sufficient by unit displacement. Trace-hull
domination forbids that departure, giving the contradiction.

## Replay

Use Lean 4.36.0 and Lake, then run `bash check.sh` here. The script
builds five release roots, replays the named artifact dependencies
and checks the axiom output. `NotchLargeSplit` splits long scans at
the first unresolved read; both exact child states and all leaf
scans are checked by the Lean kernel. The optional Python generator
is not trusted: `python3 generate.py OUTPUT_DIRECTORY` recreates
only the 15 placement shards in an empty directory.
