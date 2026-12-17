# A sharp half-rate inequality with a four-unit discovery charge

Import `SnowTillerSharp`. Namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller`.

For the queries in [T,T+n), let G count **first-ever** visits,
and D count those at initially black sites. Equivalently G is
the gain in the total distinct-site count. These are not the
distinct sites, or the number of black reads, in a restarted run.

For **any initial board**, even of infinite support:

    2G ≤ n + 4D + 7                     all
    2G ≤ n + 4D + 6           T > 0     positive
    2G ≤ n + 4D + 4           T ≥ 3     regular windows

`Regular s T n` says every old query in this window has an
earlier positive-time visit. It excludes only the first
positive return to the initial head; no condition applies
after the window. For a prefix of N queries with a covering
list of B black sites, `cover` gives 2V ≤ N + 4B + 7 for the
distinct-site count V.

## Proof

* `SnowTiller` and `SnowTillerCarry`: localize the Breaker
  one-bit argument. The carry is needed conditionally when
  the following run begins in white. If a black discovery
  appears in the first three queries, its four units pay
  for all three queries and one unit of incoming debt.
* `SnowTillerCharge`: concatenate these pieces, including
  partial right endpoints. To cost four extra units, the
  final fragment would have to end with three fresh whites.
  Its following query then has a positive-time predecessor.
  Thus a regular window ending immediately before the first
  return to the initial head costs at most three extra units.
* `SnowTillerWindow`: split at that unique exceptional
  return, should it occur. It is itself an old hit, leaving
  at most 3 − 1 + 4 = 6 units altogether.
* `SnowTillerOpen`: treat starts T=1 and 2 separately. In
  particular, two triples starting at 2 and 7 already land
  at the initial head at 12. No later exceptional hit is
  possible. Adding the single query at T=0 costs at most one.

## Sharp offsets

`contacts` proves simultaneous equality on the even line
with exactly B marks for every B, including B=0. Its prefix
has n=8B+13, G=6B+10 and D=B. Removing the opening query
gives n=8B+12, G=6B+9 and D=B. `sharp` and `sharp_positive`
prove least offsets 7 and 6, even restricted to finite seeds.
For regular windows, `sharp_regular` proves offset 4 is least
even under an arbitrary uniform lower bound on T. This last
witness varies the seed; it is not a single-seed recurrence.

Run `bash check.sh` for strict replay and axiom audit.
