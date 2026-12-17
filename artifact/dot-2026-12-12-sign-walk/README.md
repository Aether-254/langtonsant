# Exact disjoint-return scheduling for an observed interval

Import `SignTraceWalk`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceSkip` and dependencies. All five modules
are rebuilt, then the audit is compared. Verify via
`sha256sum -c SHA256SUMS.txt`.

## Unconditional min-max identity

Take any source (no initial-board restriction) and T≤b≤t.

* A route starts at any actual query p∈[T,b] and retains observed
  directed edge indices in increasing order to reach query t.
  Its full retained length is minimized by `Price.bill s T b t`.
* A `Schedule` is an ordered list of disjoint intervals [i,j) with
  T≤i<j≤t, b<j. The endpoints are consecutive visits to one site,
  so no intermediate query is to that same site. The pay of this
  interval is j−max(b,i), counting only [b,t). Intervals may touch;
  different intervals need not use distinct sites. There is no
  phase restriction or gap threshold.
* `equal_value` proves attainment and the exact identity
  **minimum length + maximum pay = t−b**. The maximum pay is thus
  computed by subtracting the Price ledger's answer from t−b.

In fact every route induces a schedule whose credited indices are
exactly the omitted edges in [b,t), so
**retained length inside [b,t) + pay = t−b** (`decompose`). For each
minimum route no earlier edge is retained; its schedule maximizes pay
and the full length identity holds (`exact_from_route`).
Conversely, from any schedule `Schedule.realize` constructs a route
retaining exactly the complement in [b,t), with full length + pay
equal to t−b. Every maximum schedule gives a minimum route
(`exact_from_schedule`). Existence of both witnesses is proved in
Lean; these are not claims of an exported schedule-enumeration program.

If the first gap crosses b, the constructed start is **i**, not b.
Skipping [i,j) is sound because the physical sites at i,j agree; no
equality of the sites at b,j is presumed. `Schedule.cross` exposes
that start and the clipped length identity. Without a crossing gap
the construction starts at b. If t=b the unique admissible schedule
is empty and the minimum cost is zero (`horizon_zero`).

The proof reuses the prior packing machinery with phase parameter zero:
no residue r satisfies r<0, so all phase tags are vacuous. This is an
internal data specialization, not a dynamical premise.

## Route-free asymptotic criteria

`Dense s` asks that for every T and K, all sufficiently long
continuations b→t with b≥T admit an unrestricted schedule leaving
K·(t−b−pay)≤t−b. This is equivalent to Route.Slow and hence to the
absence of Route.Burst for **any** source. A positive translating tail
excludes Dense.

Assuming Stable P and P>0, `tagged_iff` and `covers_iff` allow the same
test to require arbitrarily late gap starts, arbitrarily large gaps
and Sink→Source tags, or even a packing avoiding all retained edges
of each chosen optimizer. The threshold may depend on T, the requested
gap-start and gap-length bounds, and K. No common cutoff across those
choices. The optional P=104 corollary takes finite active supply and
the separate `Route.Bridge104` implication explicitly.
