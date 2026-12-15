# Exact black counts and all initial states for each positive launch

This extends `launch-cost` from upper bounds on black count to
**exact counts**. The two radii remain *upper bounds*, measured
in the Chebyshev norm from each snapshot's own head. No radius
restriction is imposed outside those two instants.

Write T=t+1 for the first translating pose at any positive period and
U=T+g for the first fixed standard phase. Let the four requested
numbers be `b = ⟨M₀,R₀,M₁,R₁⟩`, respectively the exact number of
black cells and the allowed radius at t, and then the same at T.

## Decision procedure

In `LangtonsAnt.Onset.Cost`, `check g b` is an executable Boolean
with `check_iff`: it accepts iff some finite initial state realizes
the entire specification at the prescribed t. The decision does
not depend on t.

1. The gap g must belong to the 22 allowed values. Write
   `⟨m₀,r₀,m₁,r₁⟩ = tariff g`. Both radii must be at least their
   corresponding minima.
2. Put i=103−g. In canonical guide coordinates, intersect the two
   squares about the positions at phases i and i+1 with radii R₀
   and R₁. Delete every position queried at or after i. The surviving
   set is `slots i R₀ R₁`. Membership in the entire infinite query set
   is tested by just 104 arithmetic rays (`ray_iff`).
3. The exact count pairs are **(m₀+k,m₁+k)** for every integer k
   from zero through the number of available slots inclusive. There
   are no other pairs (`spectrum`).

## All witnesses

The classification includes the full initial input at time zero.
Choose any k-element subset e of those slots. Add it to the canonical
predecessor mask, then rewind t steps. `origin t g e` constructs
that state, and `produce` certifies it. Conversely, `normal_form`
proves every realizing input is obtained this way up to a single
translation and quarter-turn rotation, with that one extra set shared
by the two snapshots. The ant's inverse step fixes even the parts
of the input before the observed launch.

`distinguish` proves that two allowed extra lists give equivalent
inputs exactly when the lists are permutations. In particular
`minimal` gives rigidity of the **whole seed** as soon as either
actual count attains its minimum for the chosen gap. These are
claims about a first positive launch with a standard future, not a
general decision procedure for eventual standardness of a given seed.

## Replay

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with absolute paths
to the checked `LaunchBill` from `launch-cost` and all transitive
dependencies, including `onset-pairs` and the release library.
